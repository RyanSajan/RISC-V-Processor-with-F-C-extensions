import struct
import math
XLEN = 32 
NUM_REGS = 32
MEM_SIZE = 1024 * 64  
def sign_extend(value, bits):
    sign_bit = 1 << (bits - 1)              #to handle signed immediate values
    return (value & (sign_bit - 1)) - (value & sign_bit)    

def get_bits(val, hi, lo):
    return (val >> lo) & ((1 << (hi - lo + 1)) - 1)       #extracts specific bit fields from instructions

class RegFile:
    def __init__(self, n):
        self.regs = [0] * n         # to initialise x0-x31 

    def __getitem__(self, idx):
        if idx == 0:                # x0 is always 0
            return 0
        return self.regs[idx]

    def __setitem__(self, idx, val):
        if idx != 0:            #x0 value cannot be modified
            self.regs[idx] = val & 0xFFFFFFFF    #this ensures that values are bounded to 32 bits

class FRegFile:
    def __init__(self, n):
        self.regs = [0.0] * n  
        self.regs[1]=3.14
        self.regs[2]=2.71
        self.regs[3]=1.618

    def __getitem__(self, idx):
        return self.regs[idx]

    def __setitem__(self, idx, val):
        self.regs[idx] = float(val)         #the register at index is loaded with float val

class Memory:
    def __init__(self, size):
        self.mem = bytearray(size)          #64kb memort
    #little endian 32 bit load
    def load_word(self, addr):
        if addr < 0 or addr >= len(self.mem) - 3:
            return 0
        return int.from_bytes(self.mem[addr:addr+4]) #reading 4 byte address from memory 
    #little endian 32 bit store
    def store_word(self, addr, val):
        if addr < 0 or addr >= len(self.mem) - 3:
            return
        self.mem[addr:addr+4] = val.to_bytes(4)   #storing 4 bytes of some data to memory
    #to load float word from memory 
    def load_float(self, addr):
        if addr < 0 or addr >= len(self.mem) - 3:
            return 0.0
        return struct.unpack('<f', self.mem[addr:addr+4])[0]
    #to store float word to memory
    def store_float(self, addr, val):
        if addr < 0 or addr >= len(self.mem) - 3:
            return
        self.mem[addr:addr+4] = struct.pack('<f', val)

class HazardUnit:
    #hazard unit
    def __init__(self): 
        self.program_ended = False  #to track program completion
        self.stall = False      #to check whether to stall or not
        self.forward_a = 0      #forward for first ALU 
        self.forward_b = 0      #forward for second ALU
    
    def detect_hazards_and_forwarding(self, if_id, id_ex, ex_mem, mem_wb):
        self.forward_a = 0
        self.forward_b = 0
        self.stall = False
        
        if id_ex.get('op') == 'lw' and id_ex.get('rd') != 0:        #to check if load would cause a hazard in id stage
            rs1 = if_id.get('rs1')                          #this is to detect the hazard
            rs2 = if_id.get('rs2')
            if id_ex.get('rd') == rs1 or id_ex.get('rd') == rs2:
                self.stall = True
                return self.stall, self.forward_a, self.forward_b
        
        if ex_mem.get('op') == 'lw' and ex_mem.get('rd') != 0:     # check if load would cause a hazard in ex stage
            rs1 = id_ex.get('rs1')                      #this is done so that 2 flushes are implemented we aren't predicting in this code!!!
            rs2 = id_ex.get('rs2')
            if ex_mem.get('rd') == rs1 or ex_mem.get('rd') == rs2:
                self.stall = True
                return self.stall, self.forward_a, self.forward_b
        
        if ex_mem.get('rd') != 0 and ex_mem.get('op') != 'nop' and ex_mem.get('op') != 'sw' and ex_mem.get('rd') is not None:
            rs1 = id_ex.get('rs1')      #this is to set up forwarding for the hazard
            rs2 = id_ex.get('rs2')
            if ex_mem.get('rd') == rs1:
                self.forward_a = 1
            if ex_mem.get('rd') == rs2:
                self.forward_b = 1
        
        if mem_wb.get('rd') != 0 and mem_wb.get('op') != 'nop' and mem_wb.get('op') != 'sw' and mem_wb.get('rd') is not None:
            rs1 = id_ex.get('rs1')
            rs2 = id_ex.get('rs2')                  #even this is used for forwarding
            if mem_wb.get('rd') == rs1 and self.forward_a == 0:
                self.forward_a = 2
            if mem_wb.get('rd') == rs2 and self.forward_b == 0:
                self.forward_b = 2
        
        return self.stall, self.forward_a, self.forward_b
def assemble_instruction(asm):
    asm = asm.strip()
    if asm == 'end':
        return 0xFFFFFFFF           #to end the program
    parts = asm.replace(',', ' ').split()
    if not parts:
        return 0
    
    op = parts[0].lower()
    regs = {'x' + str(i): i for i in range(32)} #for integer register names
    regs.update({
        'zero': 0, 'ra': 1, 'sp': 2, 'gp': 3, 'tp': 4,
        't0': 5, 't1': 6, 't2': 7, 's0': 8, 's1': 9,
        'a0': 10, 'a1': 11, 'a2': 12, 'a3': 13, 'a4': 14,
        'a5': 15, 'a6': 16, 'a7': 17, 's2': 18, 's3': 19,
        's4': 20, 's5': 21, 's6': 22, 's7': 23, 's8': 24,
        's9': 25, 's10': 26, 's11': 27, 't3': 28, 't4': 29,
        't5': 30, 't6': 31
    })
    fregs = {'f' + str(i): i for i in range(32)}    #for float register names
    
    def get_reg(reg):
        return regs.get(reg.strip(), 0)         #for integer register number
    
    def get_freg(reg):
        return fregs.get(reg.strip(), 0)        #for float register number
    
    def get_imm(imm):                       #immediate value to register conversion
        return int(imm.strip())
        
    
    inst = 0            #initial instruction
    if op == 'addi':            #for addi instruction
        rd = get_reg(parts[1])
        rs1 = get_reg(parts[2])
        imm = get_imm(parts[3])
        inst = (imm & 0xFFF) << 20 | rs1 << 15 | 0 << 12 | rd << 7 | 0x13       #to join bits to create instruction
    elif op == 'bne':       #for bne instruction
        rs1 = get_reg(parts[1])
        rs2 = get_reg(parts[2])
        imm = get_imm(parts[3])
        imm12 = ((imm & 0x1000) >> 12) << 31  
        imm11 = ((imm & 0x800) >> 11) << 7    
        imm10_5 = ((imm & 0x7E0) >> 5) << 25  
        imm4_1 = ((imm & 0x1E) >> 1) << 8   
        inst = imm12 | imm10_5 | rs2 << 20 | rs1 << 15 | 1 << 12 | imm4_1 | imm11 | 0x63            #to join bits to create instruction

    elif op == 'sw':            #for sw instruction
        rs2 = get_reg(parts[1])
        offset, rs1 = parts[2].split('(')
        rs1 = get_reg(rs1.rstrip(')'))
        imm = get_imm(offset)
        inst = ((imm >> 5) & 0x7F) << 25 | rs2 << 20 | rs1 << 15 | 2 << 12 | (imm & 0x1F) << 7 | 0x23   #to join bits to create instruction
    elif op == 'lw':            #for lw instruction
        rd = get_reg(parts[1])
        offset, rs1 = parts[2].split('(')
        rs1 = get_reg(rs1.rstrip(')'))
        imm = get_imm(offset)
        inst = (imm & 0xFFF) << 20 | rs1 << 15 | 2 << 12 | rd << 7 | 0x03           #to join bits to create instruction
    elif op == 'add':           #for add instruction
        rd = get_reg(parts[1])
        rs1 = get_reg(parts[2])
        rs2 = get_reg(parts[3])
        inst = 0 << 25 | rs2 << 20 | rs1 << 15 | 0 << 12 | rd << 7 | 0x33           #to join bits to create instruction
    elif op == 'beq':       #for beq instruction
        rs1 = get_reg(parts[1])
        rs2 = get_reg(parts[2])
        imm = get_imm(parts[3])
        imm12 = ((imm & 0x1000) >> 12) << 31 
        imm11 = ((imm & 0x800) >> 11) << 7 
        imm10_5 = ((imm & 0x7E0) >> 5) << 25  
        imm4_1 = ((imm & 0x1E) >> 1) << 8    
        inst = imm12 | imm10_5 | rs2 << 20 | rs1 << 15 | 0 << 12 | imm4_1 | imm11 | 0x63 #                  to join bits to create instruction
    elif op == 'blt':               #for blt instruction
        rs1 = get_reg(parts[1])
        rs2 = get_reg(parts[2])
        imm = get_imm(parts[3])
        imm12 = ((imm & 0x1000) >> 12) << 31 
        imm11 = ((imm & 0x800) >> 11) << 7   
        imm10_5 = ((imm & 0x7E0) >> 5) << 25  
        imm4_1 = ((imm & 0x1E) >> 1) << 8    
        inst = imm12 | imm10_5 | rs2 << 20 | rs1 << 15 | 4 << 12 | imm4_1 | imm11 | 0x63        #to join bits to create instruction

    elif op == 'bge':           #for bge instruction
        rs1 = get_reg(parts[1])
        rs2 = get_reg(parts[2])
        imm = get_imm(parts[3])
        imm12 = ((imm & 0x1000) >> 12) << 31  
        imm11 = ((imm & 0x800) >> 11) << 7    
        imm10_5 = ((imm & 0x7E0) >> 5) << 25 
        imm4_1 = ((imm & 0x1E) >> 1) << 8     
        inst = imm12 | imm10_5 | rs2 << 20 | rs1 << 15 | 5 << 12 | imm4_1 | imm11 | 0x63        #to join bits to create instruction
    elif op == 'bltu':          #for bltu instruction
        rs1 = get_reg(parts[1])
        rs2 = get_reg(parts[2])
        imm = get_imm(parts[3])
        imm12 = ((imm & 0x1000) >> 12) << 31  
        imm11 = ((imm & 0x800) >> 11) << 7   
        imm10_5 = ((imm & 0x7E0) >> 5) << 25  
        imm4_1 = ((imm & 0x1E) >> 1) << 8     
        inst = imm12 | imm10_5 | rs2 << 20 | rs1 << 15 | 6 << 12 | imm4_1 | imm11 | 0x63        #to join bits to create instruction

    elif op == 'bgeu':          #for bgeu instruction
        rs1 = get_reg(parts[1])
        rs2 = get_reg(parts[2])
        imm = get_imm(parts[3])
        imm12 = ((imm & 0x1000) >> 12) << 31  
        imm11 = ((imm & 0x800) >> 11) << 7    
        imm10_5 = ((imm & 0x7E0) >> 5) << 25 
        imm4_1 = ((imm & 0x1E) >> 1) << 8    
        inst = imm12 | imm10_5 | rs2 << 20 | rs1 << 15 | 7 << 12 | imm4_1 | imm11 | 0x63            #to join bits to create instruction

    elif op == 'slti':              #for slti instruction
        rd = get_reg(parts[1])
        rs1 = get_reg(parts[2])
        imm = get_imm(parts[3])
        inst = (imm & 0xFFF) << 20 | rs1 << 15 | 0x2 << 12 | rd << 7 | 0x13     #to join bits to create instruction
    
    elif op == 'sltiu':                 #for sltiu instruction
        rd = get_reg(parts[1])
        rs1 = get_reg(parts[2])
        imm = get_imm(parts[3])
        inst = (imm & 0xFFF) << 20 | rs1 << 15 | 0x3 << 12 | rd << 7 | 0x13     #           to join bits to create instruction
    
    elif op == 'slli':          #for slli instruction
        rd = get_reg(parts[1])
        rs1 = get_reg(parts[2])
        shamt = get_imm(parts[3]) & 0x1F  
        inst = 0 << 25 | shamt << 20 | rs1 << 15 | 0x1 << 12 | rd << 7 | 0x13       #to join bits to create instruction
    
    elif op == 'srli':              #for srli instruction
        rd = get_reg(parts[1])
        rs1 = get_reg(parts[2])
        shamt = get_imm(parts[3]) & 0x1F  
        inst = 0 << 25 | shamt << 20 | rs1 << 15 | 0x5 << 12 | rd << 7 | 0x13       #to join bits to create instruction
    
    elif op == 'srai':              #   for srai instruction
        rd = get_reg(parts[1])
        rs1 = get_reg(parts[2])
        shamt = get_imm(parts[3]) & 0x1F  
        inst = 0x20 << 25 | shamt << 20 | rs1 << 15 | 0x5 << 12 | rd << 7 | 0x13        #to join bits to create instruction

    elif op == 'flw':               #   for flw instruction
        rd = get_freg(parts[1])
        offset, rs1 = parts[2].split('(')
        rs1 = get_reg(rs1.rstrip(')'))
        imm = get_imm(offset)
        inst = (imm & 0xFFF) << 20 | rs1 << 15 | 2 << 12 | rd << 7 | 0x07           #to join bits to create instruction
    elif op == 'fadd.s':            #   for fadd.s instruction
        rd = get_freg(parts[1])
        rs1 = get_freg(parts[2])
        rs2 = get_freg(parts[3])
        inst = 0x00 << 25 | rs2 << 20 | rs1 << 15 | 0 << 12 | rd << 7 | 0x53    #to join bits to create instruction
    elif op == 'fmin.s':            #   for fmin.s instruction
        rd = get_freg(parts[1])
        rs1 = get_freg(parts[2])
        rs2 = get_freg(parts[3])
        inst = 0x14 << 25 | rs2 << 20 | rs1 << 15 | 0 << 12 | rd << 7 | 0x53        #   to join bits to create instruction
    elif op == 'fmax.s':                #   for fmax.s instruction
        rd = get_freg(parts[1])
        rs1 = get_freg(parts[2])
        rs2 = get_freg(parts[3])
        inst = 0x15 << 25 | rs2 << 20 | rs1 << 15 | 0 << 12 | rd << 7 | 0x53            #to join bits to create instruction
    elif op == 'fsqrt.s':           #   for fsqrt.s instruction
        rd = get_freg(parts[1])
        rs1 = get_freg(parts[2])
        inst = 0x05 << 25 | 0 << 20 | rs1 << 15 | 0 << 12 | rd << 7 | 0x53          #to join bits to create instruction
    return inst & 0xFFFFFFFF

class RiscVprocessor:             #riscv processor
    def __init__(self):
        self.program_ended = False          #core processor components
        self.x = RegFile(NUM_REGS)          #pipeline registers
        self.f = FRegFile(NUM_REGS)         #hazard handling signals
        self.pc = 0                         #stall signals              -            all these have been created here
        self.mem = Memory(MEM_SIZE)
        self.IF_ID = {'op': 'nop'}
        self.ID_EX = {'op': 'nop'}
        self.EX_MEM = {'op': 'nop'}
        self.MEM_WB = {'op': 'nop'}
        self.hazard_unit = HazardUnit()
        self.stall = False
        self.flush = False
        self.cycle_count = 0
        self.branch_taken = False
        self.stall_count = 0
        self.load_stalls = 0
        self.stall_after_load = False

    def initialize_memory(self, instructions):
        sim_regs = [0] * NUM_REGS       #to simulate execution of a program
        default_value = 42          #default value to be loaded in memory so that loaddoes does not take a random value from memory
        
        for asm in instructions:
            parts = asm.replace(',', ' ').split()           #for each instruction, it is split into components where opcode is always the first component
            if not parts:
                continue
            op = parts[0].lower()
            regs = {'x' + str(i): i for i in range(32)}     #initialisation of integer registers
            regs.update({               
                'zero': 0, 'ra': 1, 'sp': 2, 'gp': 3, 'tp': 4,
                't0': 5, 't1': 6, 't2': 7, 's0': 8, 's1': 9,
                'a0': 10, 'a1': 11, 'a2': 12, 'a3': 13, 'a4': 14,
                'a5': 15, 'a6': 16, 'a7': 17, 's2': 18, 's3': 19,
                's4': 20, 's5': 21, 's6': 22, 's7': 23, 's8': 24,
                's9': 25, 's10': 26, 's11': 27, 't3': 28, 't4': 29,
                't5': 30, 't6': 31
            })
            
            def get_reg(reg):             #for integer register number      
                return regs.get(reg.strip(), 0)
            
            def get_imm(imm):           #immediate value to register conversion
                return int(imm.strip())
            if op == 'addi':                #extracts different parts from the instruction
                rd = get_reg(parts[1])
                rs1 = get_reg(parts[2])
                imm = get_imm(parts[3])
                sim_regs[rd] = sim_regs[rs1] + imm
            elif op == 'add':       #extracts different parts from the instruction
                rd = get_reg(parts[1])
                rs1 = get_reg(parts[2])
                rs2 = get_reg(parts[3])
                sim_regs[rd] = sim_regs[rs1] + sim_regs[rs2]
            elif op == 'lw':        #extracts different parts from the instruction
                rd = get_reg(parts[1])
                offset, rs1 = parts[2].split('(')
                rs1 = get_reg(rs1.rstrip(')'))
                imm = get_imm(offset)
                addr = sim_regs[rs1] + imm
                if 0 <= addr < MEM_SIZE - 3:
                    current_value = self.mem.load_word(addr)
                    if current_value == 0:
                        self.mem.store_word(addr, default_value)
                sim_regs[rd] = default_value
            elif op == 'sw':        #extracts different parts from the instruction
                rs2 = get_reg(parts[1])
                offset, rs1 = parts[2].split('(')
                rs1 = get_reg(rs1.rstrip(')'))
                imm = get_imm(offset)
                addr = sim_regs[rs1] + imm
                if 0 <= addr < MEM_SIZE - 3:
                    self.mem.store_word(addr, sim_regs[rs2])

    def fetch(self):            #fetch stage
        if self.program_ended:
            self.IF_ID = {'op': 'nop'}  #if program is terminated, we set the instruction to nop
            return
        elif self.stall or self.stall_after_load:           #if program is stalling, we set the instruction to nop
            return
        inst = self.mem.load_word(self.pc)      
        opcode = inst & 0x7F
        op_name = self.identify_opcode(opcode, inst)
        if (inst & 0b11) != 0b11:       #for the C extension, if the last 2 bits aren't 11, then it is compressed instruction
            inst = int.from_bytes(self.mem.mem[self.pc:self.pc+2])
            self.IF_ID = {'inst': inst, 'pc': self.pc, 'c': True, 'op': op_name}
            if not self.branch_taken:
                self.pc += 2        #pc is incremented by 2 instead of 4 since it is a c externsion instruction
        else:
            self.IF_ID = {'inst': inst, 'pc': self.pc, 'c': False, 'op': op_name}
            if not self.branch_taken:           #otherwsie, it is normal instruction
                self.pc += 4
        self.branch_taken = False

    def identify_opcode(self, opcode, inst):
        if opcode == 0x13:              #I type instructiosn
            funct3 = (inst >> 12) & 0x7
            if funct3 == 0:
                return "addi"
        elif opcode == 0x33:                #R type instructions
            return "register-op"
        return "decoded-inst" 

    def decode(self):
        if self.stall or self.stall_after_load:     #returns if stalling
            return
        
        if 'inst' not in self.IF_ID:            #if no valid instruction, then we perform nop
            self.ID_EX = {'op': 'nop'}
            return
            
        inst = self.IF_ID.get('inst', 0)        #to get instruction from if/id 
        pc = self.IF_ID.get('pc', 0)            #to get pc from if/id
        
        # Check for end instructino
        if inst == 0xFFFFFFFF:
            self.ID_EX = {'op': 'end'}
            return
        
        if self.IF_ID.get('c', False):          #to check if it is a compressed instruction
            opcode = inst & 0b11            #for compressed instruction
            funct3 = (inst >> 13) & 0x7     #for compressed instruction
            if funct3 == 0 and opcode == 0:     #c.addi
                rd = 8 + ((inst >> 2) & 0x7)
                imm = sign_extend(((inst >> 5) & 0x1F), 5)
                self.ID_EX = {'op': 'addi', 'rd': rd, 'rs1': rd, 'imm': imm, 'pc': pc}
            elif funct3 == 2 and opcode == 0:   #c.lw
                rd = 8 + ((inst >> 2) & 0x7)
                rs1 = 8 + ((inst >> 7) & 0x7)
                imm = ((inst >> 5) & 0x1) << 6 | ((inst >> 10) & 0x7) << 3 | ((inst >> 6) & 0x1) << 2
                self.ID_EX = {'op': 'lw', 'rd': rd, 'rs1': rs1, 'imm': imm, 'pc': pc}
            elif funct3 == 6 and opcode == 0:       #c.sw
                rs1 = 8 + ((inst >> 7) & 0x7)
                rs2 = 8 + ((inst >> 2) & 0x7)
                imm = ((inst >> 5) & 0x1) << 6 | ((inst >> 10) & 0x7) << 3 | ((inst >> 6) & 0x1) << 2
                self.ID_EX = {'op': 'sw', 'rs1': rs1, 'rs2': rs2, 'imm': imm, 'pc': pc}
            elif funct3 == 5 and opcode == 1:       #c.j
                imm = ((inst >> 2) & 0x1) << 5 | ((inst >> 3) & 0x3) << 1 | ((inst >> 5) & 0x1) << 7 | ((inst >> 6) & 0x1) << 6
                imm = sign_extend(imm, 8)
                self.ID_EX = {'op': 'jal', 'rd': 0, 'imm': imm, 'pc': pc}
            else:
                self.ID_EX = {'op': 'nop'}
        else:           #for normal instruction
            opcode = inst & 0x7F        #to extract opcode
            rd = get_bits(inst, 11, 7)  #to extract rd
            funct3 = get_bits(inst, 14, 12)     #and so on
            rs1 = get_bits(inst, 19, 15)
            rs2 = get_bits(inst, 24, 20)
            funct7 = get_bits(inst, 31, 25)
            opcode = inst & 0x7F
            rd = get_bits(inst, 11, 7)
            funct3 = get_bits(inst, 14, 12)
            rs1 = get_bits(inst, 19, 15)
            rs2 = get_bits(inst, 24, 20)
            funct7 = get_bits(inst, 31, 25)
            
            if opcode == 0x33:      # R-type instructions and to decode which instruction
                if funct3 == 0x2 and funct7 == 0x00:        #slt
                    op = 'slt'
                elif funct3 == 0x3 and funct7 == 0x00:          #sltu
                    op = 'sltu'
                elif funct3 == 0 and funct7 == 0: op = 'add'            #add
                elif funct3 == 0 and funct7 == 0x20: op = 'sub'     #sub
                elif funct3 == 7: op = 'and'        #and
                elif funct3 == 6: op = 'or'         #or
                elif funct3 == 4: op = 'xor'        #xor
                elif funct3 == 1: op = 'sll'        #sll
                elif funct3 == 5 and funct7 == 0: op = 'srl'        #srl
                elif funct3 == 5 and funct7 == 0x20: op = 'sra'         #sra
                elif funct3 == 0 and funct7 == 1: op = 'mul'            #mul
                elif funct3 == 4 and funct7 == 1: op = 'div'            #div
                elif funct3 == 6 and funct7 == 1: op = 'rem'            #rem
                else: op = 'nop'            #nop
                self.ID_EX = {'op': op, 'rd': rd, 'rs1': rs1, 'rs2': rs2, 'pc': pc}  #pass the instruction to the next stage
            elif opcode == 0x13:            # I-type instructions
               imm = sign_extend(get_bits(inst, 31, 20), 12)    #to sign extend the immediate values
               if funct3 == 0: op = 'addi'  #addi
               elif funct3 == 2: op = 'slti'    #slti
               elif funct3 == 3: op = 'sltiu'      #sltiu
               elif funct3 == 4: op = 'xori'        #xori
               elif funct3 == 6: op = 'ori'     #ori
               elif funct3 == 7: op = 'andi'        #andi
               elif funct3 == 1: 
                   op = 'slli'      #slli
                   imm = imm & 0x1F 
               elif funct3 == 5:
                   if (imm >> 10) & 0x1 == 0: 
                       op = 'srli'      #srli
                   else:
                       op = 'srai' #srai
                   imm = imm & 0x1F  
               else: op = 'nop'     
               self.ID_EX = {'op': op, 'rd': rd, 'rs1': rs1, 'imm': imm, 'pc': pc}          #pass the instruction to the next stage

            elif opcode == 0x03:            # I-type load instructions
                imm = sign_extend(get_bits(inst, 31, 20), 12)       #to sign extend the immediate values
                if funct3 == 2: op = 'lw'       #lw
                else: op = 'nop'            #nop
                self.ID_EX = {'op': op, 'rd': rd, 'rs1': rs1, 'imm': imm, 'pc': pc}         #pass the instruction to the next stage
            elif opcode == 0x23:
                imm = (get_bits(inst, 31, 25) << 5) | get_bits(inst, 11, 7)     #to extract immediate value
                imm = sign_extend(imm, 12)
                if funct3 == 2: op = 'sw'
                else: op = 'nop'
                self.ID_EX = {'op': op, 'rs1': rs1, 'rs2': rs2, 'imm': imm, 'pc': pc}
            elif opcode == 0x63:        # branch instructions
                imm = ((get_bits(inst, 31, 31) << 12) | (get_bits(inst, 7, 7) << 11) |          #extracts bits from the instruction
                      (get_bits(inst, 30, 25) << 5) | (get_bits(inst, 11, 8) << 1))
                imm = sign_extend(imm, 13)
            #other hardcoded op values
                if funct3 == 0: op = 'beq'
                elif funct3 == 1: op = 'bne'
                elif funct3 == 4: op = 'blt'  
                elif funct3 == 5: op = 'bge'  
                elif funct3 == 6: op = 'bltu'  
                elif funct3 == 7: op = 'bgeu' 
                else: op = 'nop'

                self.ID_EX = {'op': op, 'rs1': rs1, 'rs2': rs2, 'imm': imm, 'pc': pc}           #pass the instruction to the next stage

            elif opcode == 0x6F:            # jal instruction
                imm = ((get_bits(inst, 31, 31) << 20) | (get_bits(inst, 19, 12) << 12) |
                       (get_bits(inst, 20, 20) << 11) | (get_bits(inst, 30, 21) << 1))
                imm = sign_extend(imm, 21)
                self.ID_EX = {'op': 'jal', 'rd': rd, 'imm': imm, 'pc': pc}
            elif opcode == 0x67:            # jalr instruction
                imm = sign_extend(get_bits(inst, 31, 20), 12)
                self.ID_EX = {'op': 'jalr', 'rd': rd, 'rs1': rs1, 'imm': imm, 'pc': pc}
            elif opcode == 0x37:            # lui instruction
                imm = get_bits(inst, 31, 12) << 12
                self.ID_EX = {'op': 'lui', 'rd': rd, 'imm': imm, 'pc': pc}
            elif opcode == 0x17:            # auipc instruction
                imm = get_bits(inst, 31, 12) << 12
                self.ID_EX = {'op': 'auipc', 'rd': rd, 'imm': imm, 'pc': pc}
            elif opcode == 0x53:        # floating point instructions
                if funct3 == 0:             # ftype
                    if funct7 == 0x00: op = 'fadd.s'
                    elif funct7 == 0x04: op = 'fsub.s'
                    elif funct7 == 0x05: op = 'fsqrt.s'
                    elif funct7 == 0x14: op = 'fmin.s'
                    elif funct7 == 0x15: op = 'fmax.s'
                    else: op = 'nop'
                    self.ID_EX = {'op': op, 'rd': rd, 'rs1': rs1, 'rs2': rs2, 'pc': pc}     #pass the instruction to the next stage
                else:
                    self.ID_EX = {'op': 'nop'}
            elif opcode == 0x07:        # floating point load instructions
                imm = sign_extend(get_bits(inst, 31, 20), 12)
                self.ID_EX = {'op': 'flw', 'rd': rd, 'rs1': rs1, 'imm': imm, 'pc': pc}
            elif opcode == 0x27:        # floating point store instructions
                imm = (get_bits(inst, 31, 25) << 5) | get_bits(inst, 11, 7)
                imm = sign_extend(imm, 12)
                self.ID_EX = {'op': 'fsw', 'rs1': rs1, 'rs2': rs2, 'imm': imm, 'pc': pc}
            
            else:
                self.ID_EX = {'op': 'nop'}

    def get_forwarded_value(self, reg_id, forward_control):
        if reg_id == 0: ## x0 is always 0
            return 0
        if forward_control == 1:            #forward result from instruction currently in EX stage
            return self.EX_MEM.get('result', 0)
        elif forward_control == 2:      #forward result from instruction currently in MEM stage 
            return self.MEM_WB.get('result', 0)
        else:
            return self.x[reg_id]
    def get_forwarded_float_values(self, rs1, rs2, op):
        if op not in ['fadd.s', 'fsub.s', 'fsqrt.s', 'fmin.s', 'fmax.s']:
            return self.f[rs1], self.f[rs2]     #if not floating point instructions, it directly returns values form reigsters
        
        f_rs1_val = self.f[rs1]         #value loading
        f_rs2_val = self.f[rs2]
        
        if self.EX_MEM.get('op') in ['fadd.s', 'fsub.s', 'fsqrt.s', 'fmin.s', 'fmax.s', 'flw']:     #for floating point instructions
            if self.EX_MEM.get('rd') == rs1:        #checks if an instruction in the ex/mem stage is a floating operation or load
                f_rs1_val = self.EX_MEM.get('result', 0.0)      #if yes, then it forwards the value
            if self.EX_MEM.get('rd') == rs2:        
                f_rs2_val = self.EX_MEM.get('result', 0.0)
        
        if self.MEM_WB.get('op') in ['fadd.s', 'fsub.s', 'fsqrt.s', 'fmin.s', 'fmax.s', 'flw']:     #for floating point instructions
            if self.MEM_WB.get('rd') == rs1 and self.EX_MEM.get('rd') != rs1:       #for newer values (precedence)
                f_rs1_val = self.MEM_WB.get('result', 0.0)
            if self.MEM_WB.get('rd') == rs2 and self.EX_MEM.get('rd') != rs2:
                f_rs2_val = self.MEM_WB.get('result', 0.0)
        
        return f_rs1_val, f_rs2_val

    def execute(self):
        _, forward_a, forward_b = self.hazard_unit.detect_hazards_and_forwarding(   #detect hazards and forwarding
            self.IF_ID, self.ID_EX, self.EX_MEM, self.MEM_WB)
            
        ex = self.ID_EX #to get the instruction from the id/ex stage 
        op = ex.get('op', 'nop')
        
        rs1_val = self.get_forwarded_value(ex.get('rs1', 0), forward_a) #get fowarded value from the ex stage
        rs2_val = self.get_forwarded_value(ex.get('rs2', 0), forward_b)
        
        f_rs1_val, f_rs2_val = self.get_forwarded_float_values(ex.get('rs1', 0), ex.get('rs2', 0), op) #get fowarded float value from the ex stage
            
        result = 0 # ALU result
        taken = False
        target_pc = 0   # Target address for branches
        
        #arithemetic operation
        if op == 'add': result = rs1_val + rs2_val
        elif op == 'sub': result = rs1_val - rs2_val
        elif op == 'and': result = rs1_val & rs2_val
        elif op == 'or': result = rs1_val | rs2_val
        elif op == 'xor': result = rs1_val ^ rs2_val
        #shift operation
        elif op == 'sll': result = rs1_val << (rs2_val & 0x1F)
        elif op == 'srl': result = (rs1_val & 0xFFFFFFFF) >> (rs2_val & 0x1F)
        elif op == 'sra': result = rs1_val >> (rs2_val & 0x1F)
        #i type arithematic instruction
        elif op == 'addi': result = rs1_val + ex.get('imm', 0)
        elif op == 'andi': result = rs1_val & ex.get('imm', 0)
        elif op == 'ori': result = rs1_val | ex.get('imm', 0)
        elif op == 'xori': result = rs1_val ^ ex.get('imm', 0)
        elif op == 'mul': result = (rs1_val * rs2_val) & 0xFFFFFFFF
        elif op == 'div': 
            result = int(rs1_val / rs2_val) if rs2_val != 0 else -1
        elif op == 'rem': 
            result = rs1_val % rs2_val if rs2_val != 0 else rs1_val
        
        elif op == 'lui': result = ex.get('imm', 0)
        elif op == 'auipc': result = ex.get('pc', 0) + ex.get('imm', 0)
        #calculating immediate value of intruction
        elif op == 'lw' or op == 'sw' or op == 'flw' or op == 'fsw':
            addr = rs1_val + ex.get('imm', 0)
            result = addr
        elif op == 'slti': #if less than immediate set to 1
            result = 1 if rs1_val < ex.get('imm', 0) else 0
        elif op == 'sltiu':
            unsigned_rs1 = rs1_val & 0xFFFFFFFF #to get 32 bit register value for comparison
            unsigned_imm = ex.get('imm', 0) & 0xFFFFFFFF
            result = 1 if unsigned_rs1 < unsigned_imm else 0
        elif op == 'slt':   #set less than
            result = 1 if rs1_val < rs2_val else 0
            
        elif op == 'sltu': #set less than unsigned
            unsigned_rs1 = rs1_val & 0xFFFFFFFF                                                                
            unsigned_rs2 = rs2_val & 0xFFFFFFFF
            result = 1 if unsigned_rs1 < unsigned_rs2 else 0

        elif op == 'slli': # shift left immediate
            result = rs1_val << (ex.get('imm', 0) & 0x1F)
        elif op == 'srli': # shift right logical immediate
            result = (rs1_val & 0xFFFFFFFF) >> (ex.get('imm', 0) & 0x1F)
        elif op == 'srai': # shift right arithmetic immediate
            result = rs1_val >> (ex.get('imm', 0) & 0x1F)
        elif op == 'beq': #to take care of beq instruction
            taken, target_pc = self.execute_beq(rs1_val, rs2_val, ex)# to check if branch is taken
            result = 0 # 
            self.EX_MEM = { # to store the results in the ex/mem stage
                'op': op,
                'result': result,
                'rd': ex.get('rd'),
                'rs2': ex.get('rs2'),
                'pc': ex.get('pc'),
                'taken': taken,
                'target_pc': target_pc,
                'rs2_val': rs2_val
            }

        elif op == 'bne':
            taken, target_pc = self.execute_bne(rs1_val, rs2_val, ex)#branch if it is not equal
            result = 0  
            self.EX_MEM = {# to store the results in the ex/mem stage
                'op': op,
                'result': result,
                'rd': ex.get('rd'),
                'rs2': ex.get('rs2'),
                'pc': ex.get('pc'),
                'taken': taken,
                'target_pc': target_pc,
                'rs2_val': rs2_val
            }
        elif op == 'blt':
            taken, target_pc = self.execute_blt(rs1_val, rs2_val, ex)#branch if it less than
            result = 0  
            self.EX_MEM = {# to store the results in the ex/mem stage
                'op': op,
                'result': result,
                'rd': ex.get('rd'),
                'rs2': ex.get('rs2'),
                'pc': ex.get('pc'),
                'taken': taken,
                'target_pc': target_pc,
                'rs2_val': rs2_val
            }
        elif op == 'bge':
            taken, target_pc = self.execute_bge(rs1_val, rs2_val, ex)# branch if it is greater than or equal
            result = 0  
            self.EX_MEM = {# to store the results in the ex/mem stage
                'op': op,
                'result': result,
                'rd': ex.get('rd'),
                'rs2': ex.get('rs2'),
                'pc': ex.get('pc'),
                'taken': taken,
                'target_pc': target_pc,
                'rs2_val': rs2_val
            }
        elif op == 'bltu':
            taken, target_pc = self.execute_bltu(rs1_val, rs2_val, ex)# branch if it is less than unsigned
            result = 0  
            self.EX_MEM = {# to store the results in the ex/mem stage
                'op': op,
                'result': result,
                'rd': ex.get('rd'),
                'rs2': ex.get('rs2'),
                'pc': ex.get('pc'),
                'taken': taken,
                'target_pc': target_pc,
                'rs2_val': rs2_val
            }
        elif op == 'bgeu':
            taken, target_pc = self.execute_bgeu(rs1_val, rs2_val, ex)# branch if it is greater than or equal unsigned
            result = 0  
            self.EX_MEM = {# to store the results in the ex/mem stage
                'op': op,
                'result': result,
                'rd': ex.get('rd'),
                'rs2': ex.get('rs2'),
                'pc': ex.get('pc'),
                'taken': taken,
                'target_pc': target_pc,
                'rs2_val': rs2_val
            }
        #j type instructions
        elif op == 'jal':
            result = ex.get('pc', 0) + 4 #return addreess is PC+4
            target_pc = ex.get('pc', 0) + ex.get('imm', 0)#calculating the jump address
            self.pc = target_pc #updating the pc
            self.branch_taken = True 
        elif op == 'jalr':
            result = ex.get('pc', 0) + 4
            target_pc = (rs1_val + ex.get('imm', 0)) & ~1
            self.pc = target_pc
            self.branch_taken = True
        #f type instructions
        elif op == 'fadd.s':
            result = f_rs1_val + f_rs2_val #add
        elif op == 'fsub.s':
            result = f_rs1_val - f_rs2_val #sub
        elif op == 'fsqrt.s':
            result = math.sqrt(f_rs1_val) if f_rs1_val >= 0 else float('nan')
        elif op == 'fmin.s':
            # Return not a number if either input is nan, otherwise minimum
            if math.isnan(f_rs1_val) or math.isnan(f_rs2_val):
                result = float('nan')
            else:
                result = min(f_rs1_val, f_rs2_val)
        elif op == 'fmax.s':
            # Return nan if either input is nan, otherwise minimum
            if math.isnan(f_rs1_val) or math.isnan(f_rs2_val):
                result = float('nan')
            else:
                result = max(f_rs1_val, f_rs2_val)
            
        self.EX_MEM = { #update the register with the execution results which will be used later by the memory stage
            'op': op, 
            'result': result, 
            'rd': ex.get('rd'), 
            'rs2': ex.get('rs2'), 
            'pc': ex.get('pc'), 
            'taken': taken, 
            'target_pc': target_pc,
            'rs2_val': rs2_val,
            'f_rs2_val': f_rs2_val
        }
    def execute_bne(self, rs1_val, rs2_val, ex):
        taken = (rs1_val != rs2_val) #branch not taken
        target_pc = 0
        if taken: #if it is to be executed
            target_pc = ex.get('pc', 0) + ex.get('imm', 0) #calulate the target address by adding pc and immediate value in bytes
            self.pc = target_pc #updating the pc
            self.branch_taken = True
            self.flush = True  #flag to flush
        return taken, target_pc

    def execute_beq(self, rs1_val, rs2_val, ex):
        taken = (rs1_val == rs2_val)# branch taken
        target_pc = 0
        if taken:#  if it is to be executed
            target_pc = ex.get('pc', 0) + ex.get('imm', 0)# calulate the target address by adding pc and immediate value in bytes
            self.pc = target_pc# updating the pc
            self.branch_taken = True# flag to flush
            self.flush = True  
        return taken, target_pc
    def execute_blt(self, rs1_val, rs2_val, ex):
        taken = (rs1_val < rs2_val)  # branch less than
        target_pc = 0
        if taken:# if it is to be executed
            target_pc = ex.get('pc', 0) + ex.get('imm', 0)# calulate the target address by adding pc and immediate value in bytes
            self.pc = target_pc# updating the pc
            self.branch_taken = True# flag to flush
            self.flush = True  
        return taken, target_pc

    def execute_bge(self, rs1_val, rs2_val, ex):
        taken = (rs1_val >= rs2_val) # branch greater than or equal
        target_pc = 0
        if taken:# if it is to be executed
            target_pc = ex.get('pc', 0) + ex.get('imm', 0)# calulate the target address by adding pc and immediate value in bytes
            self.pc = target_pc # updating the pc
            self.branch_taken = True # flag to flush
            self.flush = True 
        return taken, target_pc

    def execute_bltu(self, rs1_val, rs2_val, ex):
        unsigned_rs1 = rs1_val & 0xFFFFFFFF #to get 32 bit register value for comparison
        unsigned_rs2 = rs2_val & 0xFFFFFFFF

        taken = (unsigned_rs1 < unsigned_rs2) # branch less than unsigned
        target_pc = 0 
        if taken:# if it is to be executed
            target_pc = ex.get('pc', 0) + ex.get('imm', 0) # calulate the target address by adding pc and immediate value in bytes
            self.pc = target_pc # updating the pc
            self.branch_taken = True
            self.flush = True  # flag to flush
        return taken, target_pc

    def execute_bgeu(self, rs1_val, rs2_val, ex):
        unsigned_rs1 = rs1_val & 0xFFFFFFFF # to get 32 bit register value for comparison
        unsigned_rs2 = rs2_val & 0xFFFFFFFF

        taken = (unsigned_rs1 >= unsigned_rs2) 
        target_pc = 0
        if taken:# if it is to be executed
            target_pc = ex.get('pc', 0) + ex.get('imm', 0)# calulate the target address by adding pc and immediate value in bytes
            self.pc = target_pc# updating the pc
            self.branch_taken = True
            self.flush = True # flag to flush
        return taken, target_pc


    def memory(self):
        # getting the instruction data from the ex mem stage
        ex = self.EX_MEM
        op = ex.get('op', 'nop')# get operation or nop
        result = ex.get('result', 0)# getting the alu result
        mem_result = result
        
        if op == 'lw':# load word
            mem_result = self.mem.load_word(result)# load the value from the memory
        elif op == 'sw':#store word
            self.mem.store_word(result, ex.get('rs2_val', 0))# store the value in the memory
        elif op == 'flw':#load floating point word
            mem_result = self.mem.load_float(result)
        elif op == 'fsw':#store floating point word
            self.mem.store_float(result, ex.get('f_rs2_val', 0.0))
            
        self.MEM_WB = {#update the mem/wb stage with the results
            'op': op, 
            'result': mem_result, 
            'rd': ex.get('rd', 0)
        }

    def writeback(self):
        wb = self.MEM_WB #to get the instruction from the mem/wb stage
        op = wb.get('op', 'nop')
        
        if op == 'end':
            self.program_ended = True #if end then flag to terminate the program
        elif op in ('add', 'sub', 'and', 'or', 'xor', 'sll', 'srl', 'sra', 
                    'addi', 'andi', 'ori', 'xori', 'mul', 'div', 'rem', 
                    'lui', 'auipc', 'jal', 'jalr', 'lw'):
            self.x[wb.get('rd', 0)] = wb.get('result', 0) #write the result into the register
        elif op in ('fadd.s', 'fsub.s', 'flw', 'fsqrt.s', 'fmin.s', 'fmax.s'):
            self.f[wb.get('rd', 0)] = wb.get('result', 0.0) #write the result into the register

    def hazard_detect(self):
        #checking for load and floating load word hazards
        if self.ID_EX.get('op') in ('lw', 'flw') and ( #checking for hazard by comparing the instruction in the id/ex stage
            self.ID_EX.get('rd') == self.IF_ID.get('rs1') or #to if/id stage
            self.ID_EX.get('rd') == self.IF_ID.get('rs2')):
            self.stall = True
            self.load_stalls += 1
            return True

        if self.EX_MEM.get('op') in ('lw', 'flw') and ( # checking for hazard by comparing the instruction in the ex/mem stage
            self.EX_MEM.get('rd') == self.ID_EX.get('rs1') or
            self.EX_MEM.get('rd') == self.ID_EX.get('rs2')):
            self.stall = True
            self.load_stalls += 1 #calculating the total number of stalls the will be required
            return True
        
        self.stall = False #if no hazard detected 
        return False
    def step(self):
        prev_state = {
            'pc': self.pc,
            'IF_ID': self.IF_ID.copy() if isinstance(self.IF_ID, dict) else None,
            'ID_EX': self.ID_EX.copy() if isinstance(self.ID_EX, dict) else None,
            'EX_MEM': self.EX_MEM.copy() if isinstance(self.EX_MEM, dict) else None,
            'MEM_WB': self.MEM_WB.copy() if isinstance(self.MEM_WB, dict) else None
        }

        self.writeback() # write back the results
        self.memory() # memory stage
        self.execute() # execute stage
        
        self.hazard_detect() # hazard detection
        
        if self.flush:# handling the stalls by flushing the pipeline
            self.IF_ID = {'op': 'nop'}
            self.ID_EX = {'op': 'nop'}
            self.flush = False
        elif not self.stall and not self.stall_after_load:# if no hazard contnue
            self.decode()
            self.fetch()
        else:
            self.ID_EX = {'op': 'nop'}
            
        self.cycle_count += 1 #increment the cycle count
        if self.stall:
            self.stall_count += 1 #storing the number of stalls
        if self.stall_after_load:
            self.stall_after_load = False #clearing memory stalls
            self.stall_count += 1 #increment the stall count

    def print_registers(self):# to print register values
        print("\nInteger Registers (x0-x31):")
        for i in range(NUM_REGS):
            print(f"x{i:2d} = {self.x[i]:10d} (0x{self.x[i]:08x})")
        
        print("\nFloating-Point Registers (f0-f31):")
        for i in range(NUM_REGS):
            print(f"f{i:2d} = {self.f[i]:.8f}")
            
    def print_pipeline_state(self):# to print the pipeline state
        print(f"\nCycle {self.cycle_count}:")
        print(f"PC: {self.pc:#x}")
        
        if_id_op = self.IF_ID.get('op', 'nop')
        id_ex_op = self.ID_EX.get('op', 'nop')
        ex_mem_op = self.EX_MEM.get('op', 'nop')
        mem_wb_op = self.MEM_WB.get('op', 'nop')
    
        print(f"IF/ID: {if_id_op} (PC: {self.IF_ID.get('pc', 0):#x})")
        print(f"ID/EX: {id_ex_op} (rd: {self.ID_EX.get('rd', 0)})")
        print(f"EX/MEM: {ex_mem_op} (result: {self.EX_MEM.get('result', 0)})")
        print(f"MEM/WB: {mem_wb_op}")
        print(f"Stall: {self.stall or self.stall_after_load}")
        print(f"ID/EX: {id_ex_op} (rd: {self.ID_EX.get('rd', 0)}, rs1:={self.x[self.ID_EX.get('rs1', 0)]}, rs2:={self.x[self.ID_EX.get('rs2', 0)]})")

        
        if self.stall:
            print("  Stall reason: data hazard")
        if self.stall_after_load:
            print("  Stall reason: memory access")

    
    def print_statistics(self):
        print("\nProgram execution data:")
        print(f"Total clock cycles: {self.cycle_count}")
        print(f"Stall cycles: {self.stall_count}")
        print(f"Load stalls: {self.load_stalls}")
if __name__ == "__main__":
    cpu = RiscVprocessor()
    #predefined instructions
    instructions = [
    "addi x1, x0, 10",
    "addi x2, x0, 5",     
    "addi x3, x0, 0",     
    "addi x4, x0, 100",     
    "addi x5, x0, 104",     
    "addi x6, x0, 0",  
    "addi x8, x0, 0",       
    "flw f4, 0(x4)",         
    "flw f5, 0(x5)",         
    "fadd.s f6, f4, f5",  
    "fmin.s f7, f4, f5",     
    "beq x1, x2, 8",        
    "addi x7, x0, 42",       
    "end"                
]

    float1_val = 3.14
    float2_val = 2.71
    float1_addr = 100
    float2_addr = 104

    float1_bytes = struct.pack('<f', float1_val) #convert float to bytes
    float2_bytes = struct.pack('<f', float2_val)
    # Store floating point values in memory if addresses are valid
    if float1_addr + 3 < len(cpu.mem.mem):
        cpu.mem.mem[float1_addr : float1_addr + 4] = float1_bytes
    if float2_addr + 3 < len(cpu.mem.mem):
        cpu.mem.mem[float2_addr : float2_addr + 4] = float2_bytes
    
    #loading instructions into memory
    print("Loading instructions into memory...")
    for i, asm in enumerate(instructions):
        inst = assemble_instruction(asm)
        if inst == 0 and asm.strip():
            print(f"Warning: Unsupported or invalid instruction: '{asm}'. Assembling as NOP (0).")
        cpu.mem.store_word(i * 4, inst)# Store instruction in memory
        print(f"Stored '{asm}' (0x{inst:08x}) at address {i*4}")
    #program couter starts from 0
    cpu.pc = 0

    print("Starting simulation...")
    for i in range(30):
        cpu.step() #execute pipeline
        cpu.print_pipeline_state() #print result
    #display the final register values
    cpu.print_registers()
    cpu.print_statistics()