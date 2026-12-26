"""Shared RV64 tree code for the 2,752-byte images.

All generated routines are position independent, return via x1, preserve x2
and otherwise clobber registers. The caller puts a tree index in x11.
Scratch is ordinary RAM, separate from the loader's read-only inputs.
"""
from __future__ import annotations


class Asm:
    """Small RV64IM encoder. Offsets are in bytes, memory args are reg, base, offset."""

    def __init__(self):
        self.words = []
        self.labels = {}
        self.fixups = []

    @property
    def pc(self):
        return 4 * len(self.words)

    def label(self, name):
        assert name not in self.labels
        self.labels[name] = self.pc

    def emit(self, w):
        assert 0 <= w < 1 << 32
        self.words.append(w)

    def li(self, rd, n):
        lo = (n + 2048) % 4096 - 2048
        hi = (n - lo) >> 12
        if hi == 0:
            self.addi(rd, 0, lo)
        else:
            if -(1 << 19) <= hi < 1 << 19:
                self.emit((hi & 0xfffff) << 12 | rd << 7 | 0x37)
            else:
                self.li(rd, hi)
                self.slli(rd, rd, 12)
            if lo:
                self.addi(rd, rd, lo)

    def __getattr__(self, name):
        regs = dict(add=0, sub=256, mul=8, mulhu=11, divu=13, remu=15,
                    sll=1, sltu=3, xor=4, srl=5, or_=6, and_=7)
        imm = dict(addi=0, slli=1, sltiu=3, xori=4, srli=5, ori=6, andi=7)
        load = dict(ld=3, lwu=6, lbu=4)
        store = dict(sd=3, sw=2)
        branch = dict(beq=0, bne=1, bltu=6, bgeu=7)
        if name not in (regs.keys() | imm.keys() | load.keys() | store.keys() |
                        branch.keys() | {'jalr'}):
            raise AttributeError(name)

        def enc(d, a, b=0):
            assert 0 <= d < 32 and 0 <= a < 32
            if name in branch:
                self.fixups.append((self.pc, b, False))
                self.emit(a << 20 | d << 15 | branch[name] << 12 | 0x63)
                return
            if name in regs:
                assert 0 <= b < 32
                op = regs[name]
                w = (op >> 3) << 25 | b << 20 | (op & 7) << 12 | d << 7 | 0x33
            else:
                assert -2048 <= b < 2048
                if name in ('slli', 'srli'):
                    assert 0 <= b < 64
                if name in store:
                    w = (b & 0xfe0) << 20 | d << 20 | store[name] << 12 | (b & 31) << 7 | 0x23
                else:
                    w = (b & 0xfff) << 20 | d << 7
                    if name in load:
                        w |= load[name] << 12 | 3
                    elif name == 'jalr':
                        w |= 0x67
                    else:
                        w |= imm[name] << 12 | 0x13
            self.emit(w | a << 15)
        return enc

    def jump(self, label, link=0):
        self.fixups.append((self.pc, label, True))
        self.emit(link << 7 | 0x6f)

    def finish(self):
        words = list(self.words)
        for pc, label, jump in self.fixups:
            delta = self.labels[label] - pc
            if jump:
                assert -(1 << 20) <= delta < 1 << 20
                enc = ((delta & 0x100000) << 11 | (delta & 0x7fe) << 20 |
                       (delta & 0x800) << 9 | (delta & 0xff000))
            else:
                assert -4096 <= delta < 4096
                enc = ((delta & 0x1000) << 19 | (delta & 0x7e0) << 20 |
                       (delta & 0x1e) << 7 | (delta & 0x800) >> 4)
            words[pc // 4] |= enc
        return words


HT_N = (512, 992, 512, 412)
PACKET = 0x2000
ANSWERS = 0x4000
COEFS = 0x5000
ENDS = 0x6000
TRIPLES = 0x80000
HASH = 0x73


def _madd(a):
    """(x13..15 * x19 + x16..18) divmod P_F, quotient x25, remainder x13..15.

    Alias29TreeDiv and Alias29TreePoly use the same P_F. Here x19 <= 2^32,
    the addend and accumulator are below P_F. V fits in three limbs. Take
    q = (V >> 121) // 131. Then 0 <= V - q P_F < 131 * 2^121 + 33 * q,
    so at most one correction is needed. x26 holds 131.
    """
    a.label('madd')
    a.mulhu(20, 13, 19)
    a.mul(13, 13, 19)
    a.add(13, 13, 16)
    a.sltu(21, 13, 16)
    a.add(20, 20, 21)
    a.mul(15, 15, 19)
    a.mulhu(21, 14, 19)
    a.add(15, 15, 21)
    a.add(15, 15, 18)
    a.mul(14, 14, 19)
    for r in (17, 20):
        a.add(14, 14, r)
        a.sltu(21, 14, r)
        a.add(15, 15, 21)
    a.slli(15, 15, 7)
    a.srli(20, 14, 57)
    a.or_(15, 15, 20)
    a.divu(25, 15, 26)
    a.remu(15, 15, 26)
    a.slli(14, 14, 7)
    a.srli(14, 14, 7)
    a.slli(20, 25, 5)
    a.add(20, 20, 25)
    a.add(13, 13, 20)
    a.sltu(21, 13, 20)
    a.add(14, 14, 21)
    # Compute the high part of (remainder + 33) before restoring bit 121.
    a.addi(20, 13, 33)
    a.sltu(21, 20, 13)
    a.add(21, 14, 21)
    a.srli(22, 21, 57)
    a.add(22, 22, 15)
    a.bltu(22, 26, 'repack')
    a.addi(25, 25, 1)
    a.addi(13, 20)
    a.slli(14, 21, 7)
    a.srli(14, 14, 7)
    a.li(15, 0)
    a.jalr(0, 31)
    a.label('repack')
    a.srli(21, 14, 57)
    a.slli(20, 15, 57)
    a.add(14, 14, 20)
    a.add(15, 15, 21)
    a.srli(15, 15, 7)
    a.jalr(0, 31)


def _fold(a, plain, width):
    """Load the two prior endpoints of VerificationFoldSchedule.slot.

    x9 = chain, x29 = step, x28 = ENDS, x15 = high bit of the live node.
    The early exit on a plain chain uses the zero padding set at chain start.
    """
    pairs = (plain + 1) // 2
    a.sltiu(20, 9, plain)
    a.bne(20, 0, 'header')
    a.addi(20, 9, -plain)
    a.li(21, width - 2)
    a.sub(21, 21, 29)
    a.sltiu(22, 20, 4)
    a.bne(22, 0, 'rotate')
    a.sltiu(22, 20, 6)
    a.addi(21, 21, -2)
    a.bne(22, 0, 'special')
    a.li(22, -2)
    a.beq(21, 22, 'last')
    a.addi(21, 21, -1)
    a.label('special')
    a.srli(22, 21, 63)
    a.beq(22, 0, 'rotate')
    # swap is one precisely for odd i in {4,...,8}.
    a.add(21, 21, 20)
    a.andi(21, 21, 1)
    a.addi(21, 21, pairs)
    a.jump('absorbing')
    a.label('last')
    a.li(21, pairs + 2)
    a.jump('absorbing')
    a.label('rotate')
    a.slli(20, 20, 2)
    a.li(22, 0x420415320 if pairs == 6 else 0x630315420)
    a.srl(22, 22, 20)
    a.andi(22, 22, 15)
    a.add(21, 21, 22)
    a.li(22, pairs)
    a.remu(21, 21, 22)
    a.slli(21, 21, 1)
    a.jump('pair')
    a.label('absorbing')
    a.slli(21, 21, 1)
    a.addi(21, 21, plain - 2 * pairs)
    a.label('pair')
    a.li(22, 24)
    a.mul(22, 22, 21)
    a.add(22, 22, 28)
    a.ld(20, 22)
    a.sd(20, 10, 32)
    a.ld(20, 22, 8)
    a.sd(20, 10, 40)
    a.ld(20, 22, 16)
    a.slli(20, 20, 1)
    a.or_(15, 15, 20)
    if plain % 2:
        a.addi(21, 21, 1 - plain)
        a.beq(21, 0, 'pad')
    a.ld(20, 22, 24)
    a.sd(20, 10, 48)
    a.ld(20, 22, 32)
    a.sd(20, 10, 56)
    a.ld(20, 22, 40)
    a.slli(20, 20, 2)
    a.or_(15, 15, 20)
    if plain % 2:
        a.jump('header')
        a.label('pad')
        a.sd(0, 10, 48)
        a.sd(0, 10, 56)


def leaves(layer=3, single=False):
    """Return a list of uint32 words. x11 = tree index, x10 = leaf if single.

    Save three 24-byte endpoints per leaf at TRIPLES + 72*leaf. In single
    mode save every chain mark instead at TRIPLES + 24*(54*chain + step).
    SK seed is at 16..31. Other scratch is confined to [0x2000,0x7000).
    """
    count = HT_N[layer]
    width = 43 if layer % 2 else 54
    plain = 13 if layer % 2 else 12
    a = Asm()
    if single:
        a.addi(4, 10)
    else:
        a.li(4, 0)
    a.li(5, 0)
    a.li(26, 131)
    a.li(10, PACKET)
    a.sd(11, 10, 8)
    a.li(11, 64)
    a.li(3, TRIPLES)
    a.label('group')
    a.li(6, 12)
    a.divu(6, 4, 6)
    a.li(7, 12)
    a.remu(27, 4, 7)
    a.li(7, count)
    a.sub(7, 7, 4)
    a.add(7, 7, 27)
    a.sltiu(8, 7, 12)
    a.bne(8, 0, 'length')
    a.li(7, 12)
    a.label('length')
    a.ld(20, 0, 16)
    a.sd(20, 10, 16)
    a.ld(20, 0, 24)
    a.sd(20, 10, 24)
    for off in (32, 40, 48, 56):
        a.sd(0, 10, off)
    # wirePrfHt layer tree group call seed128. Concatenate in call order.
    a.li(12, ANSWERS)
    a.slli(20, 6, 16)
    a.li(21, layer << 12 | 1)
    a.or_(20, 20, 21)
    a.li(21, 1 << 28)
    a.addi(22, 7, 1)
    a.label('prf')
    a.sd(20, 10)
    a.emit(HASH)
    a.add(20, 20, 21)
    a.addi(12, 12, 32)
    a.addi(22, 22, -1)
    a.bne(22, 0, 'prf')
    # Extract the low 2k+1 base-P_F digits by long division in radix 2^32.
    a.li(8, COEFS)
    a.slli(30, 7, 1)
    a.addi(30, 30, 1)
    a.li(29, ANSWERS)
    a.li(19, 1 << 32)
    a.li(17, 0)
    a.li(18, 0)
    a.label('coefficient')
    for r in (13, 14, 15):
        a.li(r, 0)
    a.addi(28, 12)
    a.label('limb')
    a.addi(28, 28, -4)
    a.lwu(16, 28)
    a.jump('madd', 31)
    a.sw(25, 28)
    a.bne(28, 29, 'limb')
    for i in range(3):
        a.sd(13 + i, 8, i * 8)
    a.addi(8, 8, 24)
    a.addi(30, 30, -1)
    a.bne(30, 0, 'coefficient')
    a.addi(12, 10, 64)
    a.label('leaf')
    a.li(9, 0)
    a.li(28, ENDS)
    a.label('chain')
    # startOf. Horner visits the most significant coefficient first.
    a.li(19, 22)
    a.mul(19, 19, 27)
    a.add(19, 19, 9)
    a.addi(19, 19, 1)
    for r in (13, 14, 15):
        a.li(r, 0)
    a.li(29, COEFS)
    a.addi(30, 8)
    a.label('poly')
    a.addi(30, 30, -24)
    for i in range(3):
        a.ld(16 + i, 30, i * 8)
    a.jump('madd', 31)
    a.bne(30, 29, 'poly')
    a.slli(30, 4, 16)
    a.li(20, layer << 12)
    a.or_(30, 30, 20)
    a.slli(20, 9, 28)
    a.or_(30, 30, 20)
    a.li(29, 0)
    a.li(23, width - 1)
    if layer == 3:
        a.sltiu(20, 9, 1)
        a.sub(23, 23, 20)
    for off in (32, 40, 48, 56):
        a.sd(0, 10, off)
    if single:
        a.li(3, 54 * 24)
        a.mul(3, 3, 9)
        a.li(20, TRIPLES)
        a.add(3, 3, 20)
    a.label('mark')
    if single:
        for i in range(3):
            a.sd(13 + i, 3, i * 8)
        a.addi(3, 3, 24)
    a.beq(29, 23, 'endpoint')
    _fold(a, plain, width)
    a.label('header')
    a.slli(15, 15, 40)
    a.slli(20, 29, 33)
    a.or_(15, 15, 20)
    a.or_(15, 15, 30)
    a.sd(15, 10)
    a.sd(13, 10, 16)
    a.sd(14, 10, 24)
    a.emit(HASH)
    a.ld(13, 12)
    a.ld(14, 12, 8)
    a.ld(15, 12, 16)
    a.remu(15, 15, 26)
    a.slli(14, 14, 7)
    a.srli(14, 14, 7)
    a.slli(20, 15, 57)
    a.or_(14, 14, 20)
    a.srli(15, 15, 7)
    a.addi(29, 29, 1)
    a.jump('mark')
    a.label('endpoint')
    a.li(20, 24)
    a.mul(20, 20, 9)
    a.add(20, 20, 28)
    for i in range(3):
        a.sd(13 + i, 20, i * 8)
    a.addi(9, 9, 1)
    a.sltiu(20, 9, plain + 9)
    a.bne(20, 0, 'chain')
    if not single:
        for i in range(9):
            a.ld(20, 28, (plain + 6) * 24 + i * 8)
            a.sd(20, 3, i * 8)
        a.addi(3, 3, 72)
        a.addi(4, 4, 1)
        a.addi(27, 27, 1)
        a.bltu(27, 7, 'leaf')
        a.sltiu(20, 4, count)
        a.bne(20, 0, 'group')
    a.jalr(0, 1)
    _madd(a)
    return a.finish()

# One-based heap. Each row gives the exclusive upper bound, join modulus,
# and output cap. See Uniform2752TopScan.row and Uniform2752Trees.ht.
ROWS = (
    ((2, 124, 898520), (4, 512, 10611), (8, 512, 2430), (16, 128, 1214),
     (32, 128, 448), (64, 32, 293), (128, 16, 129), (256, 16, 74),
     (512, 1, 64), (1024, 0, 8)),
    ((2, 78, 1090041), (4, 512, 9270), (8, 512, 2283), (16, 256, 1185),
     (32, 131, 627), (64, 32, 344), (128, 17, 140), (248, 16, 81),
     (256, 1, 81), (496, 1, 69), (992, 1, 9), (1984, 0, 3)),
    ((2, 90, 1328199), (4, 512, 10988), (8, 512, 2482), (16, 128, 1237),
     (32, 120, 458), (64, 32, 293), (128, 32, 135), (256, 8, 105),
     (512, 1, 64), (1024, 0, 8)),
    ((2, 524288, 1), (4, 256, 7183), (8, 128, 1492), (16, 56, 543),
     (32, 32, 263), (64, 16, 180), (103, 16, 144), (128, 1, 144),
     (206, 1, 140), (256, 1, 14), (412, 1, 13), (824, 0, 5)),
)
META = 0x92000
CONTROL = 0xb2000
LISTS = 0xc0000

# Frame offsets. Each list has its own disjoint space for two runs of at
# most cap entries and for the second pass's ordered selection of pointers.
START, END, LIMIT, MOD, LEFT, PARENT, STEP, CUR = range(0, 32, 4)
HEADER, TRIPLE, COMPLETE, OUT, USED, STOP = 32, 40, 44, 48, 52, 56
# Slot offsets. Tip records use the left pointer field for the nonce.
LO, HI, L, R, LABEL, TWIN = 0, 8, 16, 20, 24, 28


def _frames(a, layer, rows):
    n = rows[-1][0] // 2
    depth = (2*n-1).bit_length() - 1
    assert n == HT_N[layer] and TRIPLES + n*72 <= META
    assert META + 2*n*64 <= CONTROL
    assert LISTS + 72*sum(next(t for bound, _, t in rows if j < bound)
                          for j in range(2, 2*n)) < 0xfcf000
    a.li(6, META + 64)
    a.addi(4, 6)
    a.li(8, 1)          # heap index j
    a.li(9, LISTS)
    a.li(13, 1)         # first heap index of this depth
    a.li(14, depth-1)   # idx2 for an internal vertex
    a.label('init')
    a.slli(15, 13, 1)
    a.bne(8, 15, 'row')
    a.addi(13, 15)
    a.addi(14, 14, -1)
    a.label('row')
    for i, (upper, m, t) in enumerate(rows):
        a.sltiu(16, 8, upper)
        a.beq(16, 0, f'after{i}')
        a.li(17, m)
        a.li(18, 0 if i == 0 else t)
        a.jump('install')
        a.label(f'after{i}')
    a.label('install')
    for off in (START, END):
        a.sw(9, 4, off)
    a.slli(19, 18, 5)
    a.add(20, 9, 19)
    a.sw(20, 4, LIMIT)
    a.sw(17, 4, MOD)
    a.add(20, 20, 19)
    a.sw(20, 4, OUT)
    a.sw(20, 4, USED)
    a.slli(19, 18, 2)
    a.add(9, 20, 19)
    a.sw(9, 4, STOP)
    a.add(9, 9, 19)
    a.li(20, META)
    a.srli(19, 8, 1)
    a.slli(19, 19, 6)
    a.add(19, 19, 20)
    a.sw(19, 4, PARENT)
    a.sd(0, 4, STEP)
    a.beq(17, 0, 'init_tip')
    a.slli(19, 8, 7)
    a.add(19, 19, 20)
    a.sw(19, 4, LEFT)
    a.sub(19, 8, 13)
    a.slli(19, 19, 16)
    a.slli(20, 14, 28)
    a.or_(19, 19, 20)
    a.li(20, layer << 12 | 0x200)
    a.or_(19, 19, 20)
    a.jump('save_header')
    a.label('init_tip')
    a.sw(0, 4, LEFT)
    # Deep tips come first in path order. Shallow tips follow.
    a.sub(19, 8, 13)
    a.li(20, 1 << depth)
    a.bgeu(8, 20, 'tip_pos')
    a.addi(19, 8, n - (1 << depth))
    a.label('tip_pos')
    a.li(20, 72)
    a.mul(20, 20, 19)
    a.li(21, TRIPLES)
    a.add(20, 20, 21)
    a.sw(20, 4, TRIPLE)
    a.slli(19, 19, 16)
    a.li(20, layer << 12 | 0x100)
    a.or_(19, 19, 20)
    a.label('save_header')
    a.sd(19, 4, HEADER)
    a.addi(4, 4, 64)
    a.addi(8, 8, 1)
    a.sltiu(19, 8, 2*n)
    a.bne(19, 0, 'init')
    a.addi(4, 6)
    a.li(7, 0)
    a.li(26, 0)
    a.li(27, 131)
    a.li(28, META + (2*n - 1)*64)


def _ports(a):
    a.li(5, 0)
    a.li(10, PACKET)
    a.li(11, 64)
    a.addi(12, 10, 64)
    a.ld(8, 3, 8)
    a.sd(8, 10, 8)


def _tip(a, layer):
    """Tip queries use the nonce in the step field of the WOTS leaf."""
    a.label('tip')
    a.lwu(8, 4, TRIPLE)
    a.ld(9, 4, HEADER)
    a.lwu(17, 4, END)
    a.lwu(18, 4, START)
    a.sub(17, 17, 18)
    a.srli(17, 17, 5)
    a.slli(18, 17, 33)
    a.or_(9, 9, 18)
    for i in range(3):
        for j in range(2):
            a.ld(13, 8, i*24 + j*8)
            a.sd(13, 10, 16 + i*16 + j*8)
        a.ld(13, 8, i*24 + 16)
        a.slli(13, 13, 40+i)
        a.or_(9, 9, 13)
    a.sd(9, 10)
    a.emit(HASH)
    if layer in (1, 2):
        a.slli(9, 9, 24)
        a.srli(9, 9, 24)
        a.addi(9, 9, 1024)
        a.addi(9, 9, 1024)
        a.sd(9, 10)
        for i in range(4):
            a.ld(8, 12, i*8)
            a.sd(8, 10, 16+i*8)
        a.sd(0, 10, 48)
        a.sd(0, 10, 56)
        a.emit(HASH)
    a.li(18, 0)
    a.li(19, 55 if layer in (1, 2) else 56)
    a.jump('reduce')


def _read(a):
    """Resume nextP at a stored half-step, extending a child only on demand."""
    a.label('seek')
    a.beq(4, 6, 'join')
    a.lwu(8, 4, END)
    a.lwu(9, 4, LIMIT)
    a.bgeu(8, 9, 'full')
    a.lwu(8, 4, LEFT)
    a.beq(8, 0, 'tip')
    a.label('join')
    a.lwu(13, 4, STEP)
    a.andi(14, 13, 1)
    a.slli(15, 14, 6)
    a.lwu(8, 4, LEFT)
    a.add(9, 8, 15)       # child supplying the current draw
    a.xori(15, 15, 64)
    a.add(8, 8, 15)       # child supplying its partners
    a.lwu(16, 4, CUR)
    a.bne(16, 0, 'have')
    a.bne(7, 0, 'batch_draw')
    a.addi(4, 9)
    a.jump('seek')
    a.label('resume')
    a.addi(9, 4)
    a.lwu(4, 4, PARENT)
    a.lwu(13, 4, STEP)
    a.andi(14, 13, 1)
    a.xori(8, 9, 64)
    a.lwu(16, 8, START)
    a.label('have')
    a.lwu(20, 9, START)
    a.srli(21, 13, 1)
    a.slli(21, 21, 5)
    a.add(20, 20, 21)
    a.lwu(22, 8, START)
    a.add(22, 22, 21)
    a.slli(21, 14, 5)
    a.add(22, 22, 21)
    a.beq(7, 0, 'scan')
    # moreP sees only the completed first-pass lengths of the children.
    a.lwu(21, 9, COMPLETE)
    a.bgeu(20, 21, 'advance')
    a.lwu(21, 8, COMPLETE)
    a.bltu(22, 21, 'scan')
    a.addi(22, 21)
    a.label('scan')
    a.lwu(21, 20, LABEL)
    a.label('partner')
    a.bgeu(16, 22, 'advance')
    a.lwu(23, 16, LABEL)
    a.addi(16, 16, 32)
    a.bne(21, 23, 'partner')
    a.sw(16, 4, CUR)
    a.bne(14, 0, 'right')
    a.addi(17, 20)
    a.addi(18, 16, -32)
    a.jump('matched')
    a.label('right')
    a.addi(17, 16, -32)
    a.addi(18, 20)
    a.jump('matched')
    a.label('advance')
    a.addi(13, 13, 1)
    a.sw(13, 4, STEP)
    a.sw(0, 4, CUR)
    a.jump('seek')
    a.label('batch_draw')
    a.lwu(16, 8, START)
    a.lwu(20, 8, COMPLETE)
    a.sub(20, 20, 16)
    a.lwu(21, 9, COMPLETE)
    a.add(20, 20, 21)
    a.lwu(21, 9, START)
    a.sub(20, 20, 21)
    a.srli(20, 20, 5)
    a.bgeu(13, 20, 'full')
    a.jump('have')


def _pair(a):
    a.label('matched')
    a.beq(4, 6, 'offer')
    a.ld(8, 4, HEADER)
    a.sd(8, 10)
    for i, ptr in enumerate((17, 18)):
        for j in range(2):
            a.ld(8, ptr, 8*j)
            a.sd(8, 10, 16 + 16*i + 8*j)
    a.sd(0, 10, 48)
    a.sd(0, 10, 56)
    a.emit(HASH)
    a.li(19, 56)
    a.label('reduce')
    a.ld(13, 12)
    a.ld(14, 12, 8)
    a.ld(15, 12, 16)
    a.remu(15, 15, 27)
    a.sll(15, 15, 19)
    a.li(16, 64)
    a.sub(16, 16, 19)
    a.sll(14, 14, 16)
    a.srl(14, 14, 16)
    a.or_(15, 15, 14)
    a.lwu(8, 4, END)
    a.sd(13, 8, LO)
    a.sd(15, 8, HI)
    a.sw(17, 8, L)
    a.sw(18, 8, R)
    # JoinLabelWords.compute with weight (2^64 mod modulus) computed here.
    a.lwu(9, 4, PARENT)
    a.lwu(9, 9, MOD)
    a.li(16, -1)
    a.remu(16, 16, 9)
    a.addi(16, 16, 1)
    a.remu(16, 16, 9)
    a.mul(16, 16, 14)
    a.remu(19, 13, 9)
    a.add(16, 16, 19)
    a.remu(16, 16, 9)
    a.sw(16, 8, LABEL)
    a.sw(0, 8, TWIN)
    # Flag both occurrences of an equal *full* value. Multiple matches need
    # only the first old occurrence, since the rest were flagged on insertion.
    a.lwu(16, 4, START)
    a.label('twins')
    a.beq(16, 8, 'saved')
    a.ld(19, 16, LO)
    a.bne(19, 13, 'older')
    a.ld(19, 16, HI)
    a.bne(19, 15, 'older')
    a.li(26, 1)
    a.sw(26, 16, TWIN)
    a.sw(26, 8, TWIN)
    a.jump('saved')
    a.label('older')
    a.addi(16, 16, 32)
    a.jump('twins')
    a.label('saved')
    a.addi(16, 8, 32)
    a.sw(16, 4, END)
    a.beq(7, 0, 'resume')
    a.addi(16, 7, -1)
    a.beq(16, 0, 'seek')
    a.jump('use')


def _batch(a, top):
    """Finish each prefix, reuse old pairs, then remove whole-value twins.

    Reverse heap order visits both children before their parent. Sibling
    subtrees are independent in memory. All calls still use HASH.
    """
    a.label('full')
    a.bne(7, 0, 'finish_list')
    if not top:
        # restUP refuses the whole tree on a twin in the lazy prefix.
        a.bne(26, 0, 'miss')
    a.label('batch')
    a.addi(4, 28)
    a.li(7, 1)
    a.jump('seek')
    a.label('finish_list')
    a.lwu(8, 4, END)
    a.sw(8, 4, COMPLETE)
    a.lwu(8, 4, LEFT)
    a.bne(8, 0, 'combine')
    a.lwu(8, 4, START)
    a.lwu(9, 4, END)
    a.lwu(13, 4, OUT)
    a.label('tip_out')
    a.bgeu(8, 9, 'tip_end')
    a.sw(8, 13)
    a.addi(8, 8, 32)
    a.addi(13, 13, 4)
    a.jump('tip_out')
    a.label('tip_end')
    a.sw(13, 4, USED)
    a.jump('filter')
    a.label('combine')
    a.li(7, 2)
    a.lwu(28, 4, LEFT)
    a.lwu(29, 28, OUT)
    a.lwu(30, 28, USED)
    a.label('left_out')
    a.bgeu(29, 30, 'filter')
    a.lwu(31, 28, OUT + 64)
    a.label('right_out')
    a.lwu(8, 28, USED + 64)
    a.bgeu(31, 8, 'next_left')
    a.lwu(17, 29)
    a.lwu(18, 31)
    a.addi(31, 31, 4)
    a.lwu(8, 17, LABEL)
    a.lwu(9, 18, LABEL)
    a.bne(8, 9, 'right_out')
    if not top:
        # fullUP skips root pairs already offered by the first pass.
        a.bne(4, 6, 'reuse')
        a.lwu(13, 6, STEP)
        for ptr, off, extra in ((17, 0, 1), (18, 64, 0)):
            a.lwu(8, 28, START + off)
            a.addi(9, 13, extra)
            a.srli(9, 9, 1)
            a.slli(9, 9, 5)
            a.add(9, 9, 8)
            a.bgeu(ptr, 9, 'offer')
        a.jump('right_out')
        a.label('reuse')
    a.beq(4, 6, 'offer')
    a.lwu(8, 4, START)
    a.lwu(9, 4, COMPLETE)
    a.label('old_pair')
    a.bgeu(8, 9, 'matched')
    a.lwu(13, 8, L)
    a.bne(13, 17, 'next_old')
    a.lwu(13, 8, R)
    a.beq(13, 18, 'use')
    a.label('next_old')
    a.addi(8, 8, 32)
    a.jump('old_pair')
    a.label('use')
    a.lwu(9, 4, USED)
    a.sw(8, 9)
    a.addi(9, 9, 4)
    a.sw(9, 4, USED)
    a.lwu(8, 4, STOP)
    a.bltu(9, 8, 'right_out')
    a.jump('filter')
    a.label('next_left')
    a.addi(29, 29, 4)
    a.jump('left_out')
    a.label('filter')
    a.beq(4, 6, 'miss')
    a.lwu(8, 4, OUT)
    a.lwu(9, 4, USED)
    a.addi(13, 8)
    a.label('lone')
    a.bgeu(8, 9, 'filtered')
    a.lwu(14, 8)
    a.addi(8, 8, 4)
    a.lwu(15, 14, TWIN)
    a.bne(15, 0, 'lone')
    a.sw(14, 13)
    a.addi(13, 13, 4)
    a.jump('lone')
    a.label('filtered')
    a.sw(13, 4, USED)
    a.addi(4, 4, -64)
    a.beq(4, 6, 'combine')
    a.li(7, 1)
    a.jump('seek')


def _offer(a, callback, control=CONTROL):
    a.label('offer')
    if callback is None:
        a.bne(7, 0, 'selected')
        a.bne(26, 0, 'batch')
    else:
        assert 0 <= callback < 1 << 20 and callback % 4 == 0
        a.lwu(8, 3, 16)
        a.beq(8, 0, 'miss')
        a.addi(8, 8, -1)
        a.sw(8, 3, 16)
        save = (4, 6, 7, 17, 18, 26, 27, 28, 29, 30, 31)
        for i, r in enumerate(save):
            a.sd(r, 3, 24+i*8)
        a.ld(11, 3, 8)
        for r, p in ((12, 17), (15, 18)):
            a.ld(r, p)
            a.ld(r+1, p, 8)
        lo = (callback + 2048) % 4096 - 2048
        a.emit((callback - lo) | 8 << 7 | 0x37)
        a.jalr(1, 8, lo)
        a.li(3, control)
        for i, r in enumerate(save):
            a.ld(r, 3, 24+i*8)
        a.addi(9, 10, -4)
        a.beq(9, 0, 'return')
        a.bne(10, 0, 'accept')
        a.lwu(8, 3, 16)
        a.beq(8, 0, 'miss')
        _ports(a)
        a.bne(7, 0, 'right_out')
        a.jump('seek')
        a.label('accept')
        a.bne(7, 0, 'selected')
        a.bne(26, 0, 'miss')
    a.label('selected')
    for r, p in ((12, 17), (15, 18)):
        a.ld(r, p)
        a.ld(r+1, p, 8)
    a.li(10, 1)
    a.jump('return')
    a.label('miss')
    if callback is None:
        # Alias29PkExecution.kgPlan applies the same root to (0, 0)
        # only after the second pass has exhausted eligible pairs.
        for r in (12, 13, 15, 16):
            a.li(r, 0)
    a.li(10, 0)
    a.label('return')
    a.ld(1, 3)
    a.jalr(0, 1)


def tree(layer=3, callback=None):
    """Emit a shared tree routine with all headers relative to the supplied tree.

    HT3 selects the first matching root pair. Lower layers call the absolute
    offer address in callback with x11 tree, x12/13 left, x15/16 right and
    x1 return address. Return x10 = 0 to continue, 1 to accept or 4 to stop.
    On tree return x10 = 1 selects x17/x18 as pointers to those two nodes,
    x10 = 0 indicates a miss and 4 propagates a callback stop.
    """
    assert (layer == 3) == (callback is None)
    rows = ROWS[layer]
    a = Asm()
    a.li(3, CONTROL)
    a.sd(1, 3)
    a.sd(11, 3, 8)
    a.jump('leaves', 1)
    a.li(3, CONTROL)
    a.li(8, rows[0][2])
    a.sw(8, 3, 16)
    _ports(a)
    _frames(a, layer, rows)
    _read(a)
    _tip(a, layer)
    _pair(a)
    _batch(a, layer == 3)
    _offer(a, callback)
    a.label('leaves')
    a.words.extend(leaves(layer))
    return a.finish()
