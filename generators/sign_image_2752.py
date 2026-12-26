"""Build the 2752-byte sibling-carry signer from public RV64 code.

Machine input is always the secret key at 0 and message at 48. No host-side
signature fields, tree values or HASH responses are embedded in this image.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import re
import struct
from pathlib import Path

from ht3_image_2752 import Asm, leaves, tree
from pack_image_2752 import FIELDS, pack, path_moduli
from owner_image_2752 import owner_tree

SRC = Path(__file__).resolve().parents[1] / "src"
PC = 4096
DATA = 0xff6000
LUT = DATA
# x2 points to persistent state, also accessible between tree calls.
STATE = 0x18d0
COUNTER, PAID, SEED = 0, 8, 16
TARGET, PAD, PROFILE = 32, 40, 48
PATH = 56
# Tree and WOTS scratch start at 0x80000. Save the selected top tree once.
SAVED = 0x50000
BLOCK3 = 0x58000
BLOCK2 = 0x59000
# One bit for each (third, second) position, plus the disabled top positions.
assert BLOCK2 + 412 * 64 < FIELDS
CT = [54398, 55563, 55713, 55304]
WIDTH = [54, 43, 54, 43]
LENGTH = [21, 22, 21, 22]
SUM = [435, 396, 434, 397]
DP = [0x28000, 0x10000] * 2
OFF = [48, 69, 91, 112]
SHIFT = [9, 19, 28, 37]
HASH = 0x73
HALT = 1


def lean_list(module, name):
    src = (SRC / (module + ".lean")).read_text()
    data = re.search(r'def ' + name + r' : List \(BitVec 32\) :=\s*\[([^\]]+)\]', src)[1]
    return [int(s, 16) for s in re.findall(r'0x[0-9a-fA-F]+', data)]


def alias(start, end):
    """Unchanged position-independent slices of the original Sign image."""
    src = (SRC / "Alias29Images.lean").read_text().split('namespace Sign\n')[1]
    n, literal = re.search(r'def code := unpack 32 (\d+) (0x[0-9a-f]+)', src).groups()
    assert int(n) == 3322 and PC <= start < end <= PC + 4*int(n)
    code = int(literal, 16).to_bytes(int(n)*4, 'little')
    return list(struct.unpack('<%dI' % ((end-start)//4), code[start-PC:end-PC]))


def data_image():
    # Retain the Alphabet, LUT and degree table at the addresses used by
    # decode_hmsg_fields and the 46-row ring loop. Reprice the selector.
    src = (SRC / "Alias29Alphabet.lean").read_text()
    data = bytearray(2**24 - DATA)
    for i in range(5265):
        struct.pack_into('<I', data, 4*i, 128*(i % 39) + 79872*(i//39))
    p = 0xffc000 - DATA
    for name, n in zip(['top','second','middle','last','guard'], [510,510,2890,4050,510]):
        literal = re.search(r'def ' + name + r' : Nat := (0x[0-9a-fA-F]+)', src)[1]
        data[p:p+n] = int(literal,16).to_bytes(n, 'little')
        p += n
    base, p = 87300939375, 255**6
    struct.pack_into('<8Q', data, 0xfffc70-DATA, base*12896, p*16773, base,
                     p, 33546, 5713*75723, 75723, p*33546)
    p = 0xfffd38 - DATA
    data[p:p+46] = bytes([7]*4 + [6]*4 + [8]*24 + [7]*12 + [11,13])
    return bytes(data)


def field(i):
    return FIELDS + 24*i


def jump_if(a, cond, r, s, dest):
    """Far conditional jump, with the supplied comparison, unsigned."""
    skip = ('skip', a.pc)
    getattr(a, dict(eq='bne', ne='beq', lt='bgeu', ge='bltu')[cond])(r, s, skip)
    a.jump(dest)
    a.label(skip)


def save_top(a):
    """Breadth-first copy of only the two selected subtrees, indexed by heap.
    Heap 2..411 are internal. Heap 412..823 are leaves with saved nonces.
    """
    a.li(3, SAVED)
    a.sw(17, 3, 64)
    a.sw(18, 3, 96)
    a.li(4, 2)
    a.label('copy')
    a.slli(5, 4, 5)
    a.add(6, 3, 5)
    a.lwu(7, 6)
    for i in (0, 8, 16):
        a.ld(10, 7, i)
        a.sd(10, 6, i)
    a.li(11, 412)
    a.bgeu(4, 11, 'advance')
    a.add(5, 6, 5)
    a.sw(10, 5)
    a.srli(10, 10, 32)
    a.sw(10, 5, 32)
    a.sw(5, 6, 16)
    a.addi(5, 5, 32)
    a.sw(5, 6, 20)
    a.label('advance')
    a.addi(4, 4, 1)
    a.li(11, 824)
    a.bltu(4, 11, 'copy')
    for j in range(2):
        a.ld(10, 3, 64+32*j)
        a.ld(11, 3, 72+32*j)
        a.srli(10, 10, 19)
        a.slli(12, 11, 45)
        a.or_(10, 10, 12)
        a.srli(11, 11, 19)
        a.li(12, 5*75723)
        a.jump('divide', 1)
        a.li(6, 5)
        a.divu(12, 12, 6)
        a.sd(12, 2, 4992+8*j-STATE)
        a.sd(10, 2, 5008+16*j-STATE)
        a.sd(11, 2, 5016+16*j-STATE)


def startup(a):
    a.label('entry')
    a.li(2, STATE)
    a.li(11, 0)
    a.jump(('tree',3), 1)
    jump_if(a, 'eq', 10, 0, 'reject')
    save_top(a)
    for layer in (3, 0):
        for r, value in enumerate([DP[layer],11,WIDTH[layer],SUM[layer]], 10):
            a.li(r, value)
        a.jump('counts', 1)
    # The first chain of HT3 has width 42. Store a separate row for
    # the size-11 left block without the forbidden first digit 42.
    a.li(3, DP[3] + 11*8192 + 512)
    a.li(4, DP[3] + 10*8192 + 512 - 42*8)
    a.li(5, DP[3] + 11*8192 + 4608)
    a.li(6, SUM[3]+1)
    a.label('narrow')
    a.ld(7, 3)
    a.ld(8, 4)
    a.sub(7, 7, 8)
    a.sd(7, 5)
    for i in [3,4,5]:
        a.addi(i, i, 8)
    a.addi(6, 6, -1)
    a.bne(6, 0, 'narrow')
    a.words.extend(lean_list('SaltBlockExample', 'seedCode'))
    a.words.extend(lean_list('SaltBlockExample', 'setupCode'))
    a.sd(8, 2, SEED)
    a.sd(9, 2, SEED+8)
    a.label('resume')
    a.ld(8, 2, SEED)
    a.ld(9, 2, SEED+8)
    a.ld(25, 2, COUNTER)
    a.li(26, 1 << 25)
    a.li(3, LUT)
    a.li(4, 5265)
    a.li(27, 29)
    a.li(28, 10782720)
    a.li(29, 223142400)
    a.li(30, 256*745*960)
    a.li(31, 256*820*32)
    a.li(5, PC)
    # Restore the tag-3 input after a failed paid attempt.
    a.li(6, 3)
    a.sd(6, 5)
    for i in range(0, 32, 8):
        a.ld(6, 0, 48+i)
        a.sd(6, 5, 24+i)
    a.sd(0, 5, 56)
    a.jump('budget')
    a.label('scan')
    a.addi(18, 25, 0)
    a.words.extend(lean_list('SaltBlockExample', 'scanCode'))
    a.words.extend(lean_list('Alias29DigestGateInit', 'init'))
    a.words.extend(lean_list('Alias29DigestGateCode', 'code'))
    # Alias29.Map.point: only need the half of the top tree on a miss.
    a.remu(13, 15, 27)
    a.mul(13, 13, 28)
    a.remu(14, 7, 4)
    a.slli(14, 14, 2)
    a.add(14, 14, 3)
    a.lwu(14, 14)
    a.add(13, 13, 14)
    a.srli(14, 6, 18)
    a.andi(15, 14, 127)
    a.add(13, 13, 15)
    a.srli(14, 14, 7)
    a.andi(14, 14, 15)
    a.li(15, 4992)
    a.mul(14, 14, 15)
    a.add(13, 13, 14)
    a.sub(14, 13, 29)
    a.sltu(14, 14, 31)
    a.sltu(15, 13, 30)
    a.or_(14, 14, 15)
    a.slli(14, 14, 3)
    a.add(14, 14, 2)
    a.ld(24, 14, 4992-STATE)
    a.words.extend(lean_list('Alias29DigestGateDispatch', 'test'))
    a.jump('marked')
    a.label('skip')
    a.addi(25, 25, 1)
    a.label('budget')
    a.bltu(25, 26, 'scan')
    a.label('reject')
    a.li(5, HALT)
    a.li(10, 1)
    a.emit(HASH)
    a.label('marked')
    a.jump('coordinates', 1)
    a.beq(10, 0, 'skip')
    # History: one byte per failed third coordinate and one bit per
    # failed pair. x18,x19 retain the addresses through the slot check.
    a.li(18, BLOCK3)
    a.add(18, 18, 12)
    a.lbu(6, 18)
    a.bne(6, 0, 'skip')
    a.li(19, BLOCK2)
    a.slli(6, 12, 6)
    a.add(19, 19, 6)
    a.srli(6, 13, 3)
    a.add(19, 19, 6)
    a.andi(6, 13, 7)
    a.li(20, 1)
    a.sll(20, 20, 6)
    a.lbu(6, 19)
    a.and_(6, 6, 20)
    a.bne(6, 0, 'skip')
    for i, r in enumerate((18,19,20)):
        a.sd(r, 2, 64+8*i)
    a.addi(25, 25, 1)
    a.sd(25, 2, COUNTER)
    a.ld(6, 2, PAID)
    a.addi(6, 6, 1)
    a.sd(6, 2, PAID)
    a.li(7, PC)
    a.li(6, FIELDS)
    for i in [0,8]:
        a.ld(15, 7, 8+i)
        a.sd(15, 6, i)
    a.jump('decode', 1)
    for r, leaf, threshold in [(6, 1, 960), (7, 3, 312)]:
        a.ld(r, 2, 4328+8*leaf-STATE)
        a.sltiu(r, r, threshold)
        a.xori(r, r, 1)
    a.slli(7, 7, 1)
    a.or_(6, 6, 7)
    a.sd(6, 2, PROFILE)
    # Start at the far end of the quotient array, walk towards field 144.
    a.li(6, field(180))
    a.sd(6, 2, PATH)
    a.jump('attached')
    a.label('failed3')
    a.ld(6, 2, 64)
    a.li(7, 1)
    # SB x7,0(x6)
    a.emit(0x00730023)
    a.jump('retry')
    a.label('failed2')
    a.ld(6, 2, 72)
    a.ld(7, 2, 80)
    a.lbu(8, 6)
    a.or_(7, 7, 8)
    a.emit(0x00730023)
    a.label('retry')
    a.ld(6, 2, PAID)
    a.li(7, 26)
    a.bgeu(6, 7, 'reject')
    a.jump('resume')
    for name, lo, hi in [
        ('counts',0x2c70,0x2d2c), ('divide',0x2644,0x268c),
        ('coordinates',0x268c,0x2804), ('decode',0x2804,0x2c70)
    ]:
        a.label(name)
        a.words.extend(alias(lo, hi))


NX = [3200990800998976256042389329134010, 3133848225165727269093951078903182,
      3125430406857011707020086152918290, 3148529139868753445447607718517575]
DIGITS = 0x42000
GROUP = 0x4000


def offer(a, layer):
    """Offer one pair to the selected WOTS leaf in the next layer.
    x12/13, x15/16 are the ordered children. The callback preserves x2.
    On a hit, unrank and screen before committing to the pair.
    """
    l = layer
    a.label(('offer',l))
    a.li(10, GROUP)
    a.ld(6, 2, 4328+8*l-STATE)
    a.slli(6, 6, 12)
    a.ori(6, 6, 4+(l<<8))
    a.sd(6, 10)
    a.ld(6, 2, 4320-STATE)
    a.srli(6, 6, SHIFT[l])
    a.sd(6, 10, 8)
    for i, r in enumerate((12,13,15,16,0,0)):
        a.sd(r, 10, 16+8*i)
    a.li(5, 0)
    a.li(11, 64)
    a.addi(12, 10, 64)
    a.emit(HASH)
    # Uniform2752DrawDiv: estimate from bits 80..143. The residual
    # lies in [0,2*NX), so its low 128 bits suffice for the correction.
    a.ld(6, 12, 16)
    a.slli(6, 6, 48)
    a.ld(7, 12, 8)
    a.srli(8, 7, 16)
    a.or_(6, 6, 8)
    a.li(8, (1 << 175)//NX[l])
    a.mulhu(6, 6, 8)
    a.srli(6, 6, 31)
    a.ld(11, 12)
    a.li(8, NX[l] % (1 << 64))
    a.li(9, NX[l] >> 64)
    a.mul(12, 6, 9)
    a.sub(12, 7, 12)
    a.mulhu(7, 6, 8)
    a.sub(12, 12, 7)
    a.mul(7, 6, 8)
    a.sltu(13, 11, 7)
    a.sub(11, 11, 7)
    a.sub(12, 12, 13)
    a.bltu(12, 9, ('gate',l))
    a.bne(12, 9, ('adjust',l))
    a.bltu(11, 8, ('gate',l))
    a.label(('adjust',l))
    a.addi(6, 6, 1)
    a.sltu(13, 11, 8)
    a.sub(11, 11, 8)
    a.sub(12, 12, 9)
    a.sub(12, 12, 13)
    a.label(('gate',l))
    a.li(7, ((1 << 24)//131)*CT[l])
    a.bgeu(6, 7, ('no',l))
    a.li(7, CT[l])
    a.remu(6, 6, 7)
    a.ld(7, 2, TARGET)
    a.beq(6, 7, ('hit',l))
    a.label(('no',l))
    a.li(10, 0)
    a.jalr(0, 1)
    a.label(('hit',l))
    a.addi(31, 1, 0)
    a.li(8, DP[l] + 11*8192 + 512 + (4096 if l == 3 else 0))
    a.li(9, DP[l] + (LENGTH[l]-11)*8192 + 512 + SUM[l]*8)
    # Same sum split as Rank.decode. The left count for HT3 is the
    # narrow count. Subsequent digits use the ordinary width-43 rows.
    a.words.extend(alias(0x2d74,0x2db8))
    a.jump('divide', 1)
    a.addi(19, 12, 0)
    if l == 3:
        a.li(7, 4096)
        a.sub(8, 8, 7)
    a.addi(11, 8, 0)
    a.li(13, DIGITS)
    a.li(14, 11)
    a.jump('half', 1)
    a.addi(10, 19, 0)
    a.addi(11, 9, 0)
    a.li(14, LENGTH[l]-11)
    a.jump('half', 1)
    a.addi(1, 31, 0)
    # Reject more than two zero starts and missing pair visits.
    a.li(13, DIGITS)
    a.li(14, 0)
    a.li(15, WIDTH[l]-1)
    a.li(16, LENGTH[l])
    a.label(('starts',l))
    a.ld(6, 13)
    if l == 3:
        a.addi(7, 16, -LENGTH[l])
        a.sltiu(7, 7, 1)
        a.add(6, 6, 7)
    a.sltu(6, 6, 15)
    a.add(14, 14, 6)
    a.addi(13, 13, 8)
    a.addi(16, 16, -1)
    a.bne(16, 0, ('starts',l))
    a.sltiu(7, 14, LENGTH[l]-2)
    a.bne(7, 0, ('refuse',l))
    a.li(14, 0)
    pairs = 6+l%2
    offsets = ([0,2,3,5,1,4,0,2,4], [0,2,4,5,1,3,0,3,6])[l%2]
    for i, offset in enumerate(offsets):
        a.ld(6, 13, (i-9)*8)
        delay = 0 if i < 4 else 2 if i < 6 else 3
        for j in range(delay+pairs):
            if j >= delay:
                p = (offset+j-delay) % pairs
            elif delay == 3 and j == 0:
                p = pairs+2
            else:
                p = pairs + (j-(delay-2)+(i in (5,7)))%2
            a.sltiu(7, 6, j+1)
            a.bne(7, 0, ('next', l, i))
            a.ori(14, 14, 1 << p)
        a.label(('next', l, i))
    a.li(7, (1 << (pairs+3))-1)
    a.bne(14, 7, ('refuse',l))
    a.li(10, 1)
    a.jalr(0, 1)
    a.label(('refuse',l))
    a.ld(7, 2, PAD)
    a.addi(7, 7, 1)
    a.sd(7, 2, PAD)
    a.sltiu(7, 7, 14)
    a.bne(7, 0, ('no',l))
    a.li(10, 4)
    a.jalr(0, 1)


def path(a, layer, h=0):
    """Descend the selected pair. Quotients occupy the path strip in
    reverse traversal order. Apart from the top, a root edge is a path
    quotient too. HT leaf siblings use the separate carry fields.
    """
    fts = layer is None
    if fts:
        assert h in (4,5,6)
        a.ld(19, 2, 4368-STATE)
        depth = h
    else:
        l = layer
        a.ld(19, 2, 4328+8*l-STATE)
        depth = [9,10,9,9][l]
    a.li(20, 1 << (depth-1))
    if not fts and l in (1,3):
        threshold = 960 if l == 1 else 312
        a.li(7, threshold)
        a.bltu(19, 7, ('long',l))
        a.addi(19, 19, -threshold//2)
        a.srli(20, 20, 1)
        a.label(('long',l))
    # Moduli are in root-to-leaf order in the path table. Only the
    # leafward end shortens on the short branches of HT1 and HT3.
    ix = h-4+4 if fts else l
    a.li(21, PATH_DATA+32*ix)
    a.ld(22, 2, PATH)
    a.label(('descend',ix))
    a.and_(7, 19, 20)
    a.beq(7, 0, ('keep',ix))
    a.addi(8, 17, 0)
    a.addi(17, 18, 0)
    a.addi(18, 8, 0)
    a.label(('keep',ix))
    a.ld(10, 18)
    a.ld(11, 18, 8)
    a.srli(20, 20, 1)
    if not fts:
        a.beq(20, 0, ('carry',ix))
        if l == 3:
            a.li(8, PATH_DATA+32*ix)
            a.bne(21, 8, 'other3')
            a.sltu(7, 0, 7)
            a.xori(7, 7, 1)
            a.slli(7, 7, 4)
            a.add(7, 2, 7)
            a.ld(10, 7, 5008-STATE)
            a.ld(11, 7, 5016-STATE)
            a.li(7, field(139))
            a.sd(10, 7)
            a.sd(11, 7, 8)
            a.jump(('more',ix))
            a.label('other3')
    # LHU x12,0(x21). Both HT1 and HT3 retain a modulus-one
    # parent of the tip pair on a shortened path. It is the next
    # modulus (16), not that full join, which disappears.
    a.emit(0x000ad603)
    if not fts and l in (1,3):
        a.li(7, 1)
        a.bne(20, 7, ('ordered',ix))
        a.li(12, 1)
        a.label(('ordered',ix))
    # JoinLabelWords matches the low 120 bits. Powers of two can
    # divide the whole label directly. Otherwise preserve the high
    # digit and encode 131*(low // m) + high.
    a.addi(23, 12, -1)
    a.and_(23, 23, 12)
    a.beq(23, 0, ('ordinary',ix))
    a.srli(24, 11, 56)
    a.slli(11, 11, 8)
    a.srli(11, 11, 8)
    a.label(('ordinary',ix))
    a.jump('divide', 1)
    a.beq(23, 0, ('put',ix))
    a.li(7, 131)
    a.mulhu(6, 10, 7)
    a.mul(11, 11, 7)
    a.add(11, 11, 6)
    a.mul(10, 10, 7)
    a.add(10, 10, 24)
    a.sltu(6, 10, 24)
    a.add(11, 11, 6)
    a.label(('put',ix))
    a.addi(22, 22, -24)
    a.sd(10, 22)
    a.sd(11, 22, 8)
    a.label(('more',ix))
    if fts:
        a.beq(20, 0, ('end',ix))
    a.addi(21, 21, 2)
    a.lwu(18, 17, 20)
    a.lwu(17, 17, 16)
    a.jump(('descend',ix))
    if not fts:
        a.label(('carry',ix))
        a.li(12, CT[l])
        a.jump('divide', 1)
        a.li(7, field(140+l))
        a.sd(10, 7)
        a.sd(11, 7, 8)
        a.sd(12, 2, TARGET)
        a.lwu(7, 17, 16)
        a.li(8, field(134+l))
        a.sd(7, 8)
    a.label(('end',ix))
    a.sd(22, 2, PATH)


PATH_DATA = 0xffb300


def path_table(data):
    data = bytearray(data)
    mods = path_moduli(0)
    rows = [mods[4:12], mods[12:21], mods[21:29], mods[29:36] + [0]]
    rows += [path_moduli(i)[:h] for i, h in [(0,4),(1,5),(3,6)]]
    for i, row in enumerate(rows):
        for j, m in enumerate(reversed(row)):
            struct.pack_into('<H', data, PATH_DATA-DATA+32*i+2*j, m)
    return bytes(data)


def reveal(a, l):
    """Regenerate exactly the selected WOTS leaf from the secret seed.
    This is called after saving the nested path, freeing all tree scratch.
    """
    a.ld(10, 2, 4328+8*l-STATE)
    a.ld(11, 2, 4320-STATE)
    a.srli(11, 11, SHIFT[l])
    a.jump(('leaf',l), 1)
    a.li(3, DIGITS)
    a.li(4, field(OFF[l]))
    a.li(5, 0x80000)
    a.li(6, LENGTH[l])
    a.li(7, 24)
    a.label(('reveal',l))
    a.li(8, WIDTH[l]-1)
    if l == 3:
        a.addi(9, 6, -LENGTH[l])
        a.sltiu(9, 9, 1)
        a.sub(8, 8, 9)
    a.ld(9, 3)
    a.sub(8, 8, 9)
    a.mul(8, 8, 7)
    a.add(8, 8, 5)
    for off in (0,8,16):
        a.ld(9, 8, off)
        a.sd(9, 4, off)
    a.addi(3, 3, 8)
    a.addi(4, 4, 24)
    a.addi(5, 5, 54*24)
    a.addi(6, 6, -1)
    a.bne(6, 0, ('reveal',l))


def attached(a):
    a.label('attached')
    a.li(17, SAVED+64)
    a.li(18, SAVED+96)
    path(a, 3)
    for l in (2, 1, 0):
        a.sd(0, 2, PAD)
        a.ld(11, 2, 4320-STATE)
        a.srli(11, 11, SHIFT[l])
        a.jump(('tree',l), 1)
        a.label(('result',l))
        a.li(6, 4)
        jump_if(a, 'eq', 10, 6, 'reject')
        jump_if(a, 'eq', 10, 0, ['retry','failed2','failed3'][l])
        path(a, l)
        reveal(a, l+1)
    a.jump('ring')


def shared(a):
    a.label('half')
    a.words.extend(alias(0x2e00,0x2e3c))
    for l in range(4):
        offer(a, l)
    for l in range(4):
        a.label(('tree',l))
        a.words.extend(tree(l, None if l == 3 else PC + a.labels[('offer',l+1)]))
        a.label(('leaf',l))
        a.words.extend(leaves(l, single=True))
    a.label('pack')
    a.words.extend(pack())


def pairs(n):
    # generators/uniform2754_quarter.py: each extension exposes the new
    # left against old right, then new right against all left.
    for i in range(n):
        for j in range(i):
            yield i,j
        for j in range(i+1):
            yield j,i


PAIR_DATA = 0xffb400
ROW2 = 0x44000
QUARTERS = 0x49000
SELECTED = 0x4b000


def data():
    blob = bytearray(path_table(data_image()))
    p = PAIR_DATA-DATA
    for i,(left,right) in enumerate(list(pairs(25))[:616]):
        struct.pack_into('<BB', blob, p+i*2, left,right)
    return bytes(blob)


def ring(a):
    """Ring rows 45 down to 2 use the original guarded FTS.
    Then generate each owner's four quarter lists (five nonce choices)
    and two half lists. Preserve the selected owner's degree marks.
    """
    a.label('ring')
    a.words.extend(alias(0x2ecc,0x2f8c))
    a.label('ordinary')
    a.words.extend(alias(0x2f8c,0x31f0))
    a.li(25, 2)
    a.bgeu(9, 25, 'ordinary')
    a.label('row2')
    a.li(6, 8192)
    a.li(7, field(1))
    for i in range(0, 24, 8):
        a.ld(8, 6, i)
        a.sd(8, 7, i)
    a.addi(6, 6, 96)
    a.addi(7, 7, 72)
    a.li(9, 44)
    a.label('siblings')
    for i in range(0, 24, 8):
        a.ld(8, 6, i)
        a.sd(8, 7, i)
    a.addi(6, 6, 32)
    a.addi(7, 7, 24)
    a.addi(9, 9, -1)
    a.bne(9, 0, 'siblings')
    # At most 512 row-2 labels, moved clear of the owner root region.
    a.ld(6, 2, 4376-STATE)
    a.li(26, 1)
    a.sll(26, 26, 6)
    a.slli(7, 26, 3)
    a.li(8, ROW2)
    a.label('copyrow')
    for i in range(0, 24, 8):
        a.ld(13, 19, i)
        a.sd(13, 8, i)
    a.addi(19, 19, 32)
    a.addi(8, 8, 32)
    a.addi(7, 7, -1)
    a.bne(7, 0, 'copyrow')
    for h, halves, roots in [(4,25,616), (5,17,274), (6,15,211)]:
        a.li(27, halves)
        a.li(31, roots)
        a.li(7, h)
        a.beq(6, 7, 'owner_start')
    a.jump('reject')
    a.label('owner_start')
    a.li(19, ROW2)
    a.li(9, 0)
    a.li(20, 0x80000)
    a.label('owner_next')
    a.li(8, QUARTERS)
    a.ld(6, 2, 4368-STATE)
    a.bne(6, 9, 'menus')
    a.li(8, SELECTED)
    a.label('menus')
    a.ld(6, 2, 4320-STATE)
    a.slli(6, 6, 8)
    a.ori(6, 6, 231)
    a.sd(6, 10)
    a.sd(0, 10, 16)
    a.addi(22, 8, 0)
    a.li(21, 0)
    a.lbu(23, 2, 5121-STATE)
    a.slli(23, 23, 8)
    a.label('quarter')
    a.li(4, (1 << 26) + 256)
    a.slli(6, 9, 16)
    a.add(4, 4, 6)
    a.slli(6, 21, 14)
    a.add(4, 4, 6)
    a.li(25, 0)
    a.label('nonce')
    a.sw(25, 22, 48)
    a.slli(24, 25, 32)
    a.addi(6, 19, 0)
    a.addi(7, 19, 32)
    a.jump('chain', 1)
    a.addi(25, 25, 1)
    a.sltiu(6, 25, 5)
    a.bne(6, 0, 'nonce')
    a.addi(19, 19, 64)
    a.addi(21, 21, 1)
    a.sltiu(6, 21, 4)
    a.bne(6, 0, 'quarter')
    a.lbu(23, 2, 5120-STATE)
    a.slli(23, 23, 8)
    a.li(21, 0)
    a.label('halves')
    a.slli(4, 9, 15)
    a.slli(6, 21, 14)
    a.add(4, 4, 6)
    a.addi(4, 4, 256)
    a.li(25, PAIR_DATA)
    a.slli(28, 27, 1)
    a.add(28, 28, 25)
    a.sd(28, 2, 88)
    a.label('make_half')
    a.lbu(6, 25)
    a.lbu(7, 25, 1)
    a.slli(6, 6, 6)
    a.slli(7, 7, 6)
    a.add(6, 6, 8)
    a.add(7, 7, 8)
    a.addi(7, 7, 5*64)
    a.sw(6, 22, 48)
    a.sw(7, 22, 52)
    a.li(24, 0)
    a.jump('chain', 1)
    a.addi(25, 25, 2)
    a.ld(28, 2, 88)
    a.bltu(25, 28, 'make_half')
    a.addi(8, 8, 10*64)
    a.addi(21, 21, 1)
    a.sltiu(6, 21, 2)
    a.bne(6, 0, 'halves')
    # x8 now points to the first half list.
    a.slli(21, 27, 6)
    a.add(21, 8, 21)
    a.li(25, PAIR_DATA)
    a.slli(22, 31, 1)
    a.add(22, 22, 25)
    a.ld(7, 2, 4320-STATE)
    a.slli(6, 9, 48)
    a.or_(7, 7, 6)
    a.sd(7, 10, 8)
    a.sd(0, 10, 48)
    a.sd(0, 10, 56)
    a.label('make_root')
    a.lbu(6, 25)
    a.lbu(7, 25, 1)
    a.slli(6, 6, 6)
    a.slli(7, 7, 6)
    a.add(6, 6, 8)
    a.add(7, 7, 21)
    a.sw(6, 20, 16)
    a.sw(7, 20, 20)
    a.words.extend(alias(0x3094,0x30ac))
    a.slli(15, 15, 40)
    a.slli(18, 18, 41)
    a.or_(6, 15, 18)
    a.ori(6, 6, 5 << 8)
    a.sd(6, 10)
    for i,r in enumerate((13,14,16,17)):
        a.sd(r, 10, 16+8*i)
    a.emit(HASH)
    a.ld(13, 12)
    a.ld(14, 12, 8)
    a.ld(15, 12, 16)
    a.remu(15, 15, 3)
    a.slli(15, 15, 56)
    a.slli(14, 14, 8)
    a.srli(14, 14, 8)
    a.or_(14, 14, 15)
    a.sd(13, 20)
    a.sd(14, 20, 8)
    a.addi(20, 20, 32)
    a.addi(25, 25, 2)
    a.bltu(25, 22, 'make_root')
    a.addi(9, 9, 1)
    a.bltu(9, 26, 'owner_next')
    a.jump('owners')
    a.label('chain')
    # x6/x7 input pointers, x22 output, x4 serial at degree zero,
    # x23 desired degree << 8, x24 nonce << 32 (quarter pair only).
    a.add(29, 4, 23)
    a.addi(30, 22, 24)
    a.addi(24, 24, 7*256)
    a.words.extend(alias(0x3094,0x312c))
    a.slli(28, 28, 32)
    a.srli(28, 28, 32)
    a.jump('degree')
    a.label('unary')
    a.words.extend(alias(0x3130,0x3194))
    a.label('degree')
    a.words.extend(alias(0x3194,0x31a4))
    a.bltu(4, 28, 'unary')
    for i in range(3):
        a.sd(13+i, 22, 8*i)
    a.addi(22, 22, 64)
    a.jalr(0, 1)


def owners(a):
    a.label('owners')
    a.sd(0, 2, PAD)
    a.ld(11, 2, 4320-STATE)
    a.ld(8, 2, 4376-STATE)
    for h in range(4,7):
        a.li(7, h)
        a.beq(8, 7, ('launch',h))
    a.jump('reject')
    for h in range(4,7):
        a.label(('launch',h))
        a.jump(('owner_tree',h), 1)
        a.li(6, 4)
        jump_if(a, 'eq', 10, 6, 'reject')
        jump_if(a, 'eq', 10, 0, 'retry')
        path(a, None, h)
        a.jump('opening')
    a.label('opening')
    a.li(6, field(144))
    jump_if(a, 'ne', 22, 6, 'reject')
    for row, off in ((0,16),(1,48)):
        a.lbu(7, 2, 5184+8*row+4-STATE)
        a.slli(7, 7, 2)
        a.add(6, 17, 7)
        a.xori(7, 7, 4)
        a.add(7, 17, 7)
        a.lwu(17, 6, off)
        a.lwu(18, 7, off)
        a.li(6, field(2+row))
        for i in range(3):
            a.ld(7, 18, 24+8*i)
            a.sd(7, 6, 8*i)
    a.lwu(7, 17, 48)
    a.li(6, field(138))
    a.sd(7, 6)
    reveal(a, 0)
    a.ld(10, 2, PROFILE)
    a.jump('pack', 1)
    jump_if(a, 'eq', 10, 0, 'reject')
    a.li(10, 0)
    a.li(5, HALT)
    a.emit(HASH)
    for h in range(4,7):
        a.label(('owner_tree',h))
        a.words.extend(owner_tree(h, PC + a.labels[('offer',0)]))


def build():
    a = Asm()
    startup(a)
    attached(a)
    shared(a)
    ring(a)
    owners(a)
    words = a.finish()
    blob = data()
    assert len(words)*4 + len(blob) < 1 << 20
    return words, blob, {str(k):PC+v for k,v in a.labels.items()}


def sha(blob):
    return hashlib.sha256(blob).hexdigest()


def listing(name, width, blob):
    """Emit little-endian blocks. Kernel length proofs need only the
    number of complete blocks and the length of the final short block.
    """
    stride = 256
    count = stride*8//width
    n, tail = divmod(len(blob), stride)
    rows = ['  0x' + blob[i*stride:(i+1)*stride][::-1].hex() for i in range(n)]
    text = f'def {name} : List (BitVec {width}) :=\n  blocks {width} {count} [\n'
    text += ',\n'.join(rows) + ']'
    if tail:
        text += f' ++\n  blocks {width} {tail*8//width} [0x' + blob[n*stride:][::-1].hex() + ']'
    return text


def lean(code, payload):
    words = len(code)//4
    return f"""import Admission2752

/-! Generated by generators/sign_image_2752.py with ht3_image_2752.py,
owner_image_2752.py and pack_image_2752.py. Inputs are the committed
literals in Alias29Images, Alias29Alphabet, SaltBlockExample and
Alias29DigestGateInit, Alias29DigestGateCode and Alias29DigestGateDispatch.
Each hexadecimal block has its first byte at the least significant end.

Instruction SHA-256: {sha(code)}
Data SHA-256: {sha(payload)}

This is executable image data with a size proof. The full path, cost
and correctness obligations are separate. See docs/SignerImage2752Run.md. -/

namespace Alias29.U2752.Signer
open ShrincsGolf ShrincsGolf.Riscv
set_option maxRecDepth 4000

private def blocks (w n : Nat) (xs : List Nat) : List (BitVec w) :=
  xs.flatMap fun x => List.ofFn fun i : Fin n => BitVec.ofNat w (x >>> (w*i.val))

private theorem blocks_length (w n : Nat) (xs : List Nat) :
    (blocks w n xs).length = xs.length * n := by
  induction xs with
  | nil => simp [blocks]
  | cons x xs ih =>
    unfold blocks at *
    simp only [List.flatMap_cons, List.length_append, List.length_ofFn, ih, List.length_cons]
    rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]

{listing('code',32,code)}

{listing('payload',8,payload)}

def image : Image := ⟨code, payload⟩

theorem code_length : image.code.length = {words} := by
  change code.length = _
  unfold code
  simp only [List.length_append, blocks_length]
  rfl

theorem data_length : image.data.length = {len(payload)} := by
  change payload.length = _
  unfold payload
  rw [blocks_length]
  rfl

theorem bytes : image.byteSize = {len(code)+len(payload)} := by
  rw [Image.byteSize, code_length, data_length]

theorem size_lt_limit : image.byteSize < MAX_PROGRAM_BYTES := by
  rw [bytes]
  decide

theorem base_eq : dataBase image = 0xff6000 := by
  rw [dataBase, data_length]
  decide

theorem layout_ok : LayoutValid layout size image :=
  layout_valid image size_lt_limit

theorem valid : image.Valid size layout := ⟨size_lt_limit, layout_ok⟩

#print axioms code_length
#print axioms data_length
#print axioms bytes
#print axioms size_lt_limit
#print axioms base_eq
#print axioms layout_ok
#print axioms valid

end Alias29.U2752.Signer
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true',
                        help='check the Lean module and checksum manifest without updating them')
    parser.add_argument('--out', type=Path, help='also export little-endian RV64 buffers')
    args = parser.parse_args()
    words, payload, labels = build()
    code = struct.pack('<%dI' % len(words), *words)
    module = lean(code, payload).encode()
    checksum = f'{sha(module)}  src/SignImage2752.lean\n'.encode()
    for path, content in [(SRC/'SignImage2752.lean', module),
                          (SRC.parent/'data/SignImage2752.sha256', checksum)]:
        if args.check:
            if path.read_bytes() != content:
                raise SystemExit(f'stale generated file: {path}')
        else:
            path.write_bytes(content)
    if args.out:
        args.out.mkdir(parents=True, exist_ok=True)
        hashes = ''
        for name, content in [('code.bin',code), ('data.bin',payload)]:
            (args.out/name).write_bytes(content)
            hashes += f'{sha(content)}  {name}\n'
        (args.out/'SHA256SUMS').write_text(hashes)
        manifest = dict(entry=PC, base=DATA, code=len(code), data=len(payload),
                        code_sha256=sha(code), data_sha256=sha(payload), labels=labels)
        (args.out/'manifest.json').write_text(json.dumps(manifest, indent=2) + '\n')
    print(f'{len(words)} instructions, {len(payload)} data bytes, {len(code)+len(payload)} total')


if __name__ == '__main__':
    main()
