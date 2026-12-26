"""Relocatable RV64IM packer for the sibling-carry wire in CandidateWire2752.md.

Call with jal x1 and x10 = short_HT1 + 2*short_HT3. The 180 unsigned
fields live at 0x70000, three little-endian 64-bit limbs apiece. The caller
has already taken the top, leaf and path quotients. Only the split wire
radices are checked here, not the semantic range of a reconstructed sibling.
On return x10 = 1 for success or 0 for invalid fields/profile. The output at
80..2831 is valid only on success. Preserves x1 and x2. Uses 0x72000..0x720cf
for a 26-limb mixed-radix accumulator. No data section or host calls.
"""
from __future__ import annotations
from math import prod
from ht3_image_2752 import Asm

FIELDS = 0x70000
TEMP = 0x72000
LOW_BYTES = 2549
HIGH_BYTES = 203
SIG = 80


def path_moduli(profile):
    if profile not in range(4):
        raise ValueError("profile must be in 0..3")
    a, b = profile & 1, profile >> 1
    return (
        [256] + [16, 16, 512, 512, 128][2-a-b:]
        + [16, 16, 32, 128, 128, 512, 512, 124]
        + [1] + [16, 17, 32, 131, 256, 512, 512, 78][a:]
        + [8, 32, 32, 120, 128, 512, 512, 90]
        + [1] + [16, 16, 32, 56, 128, 256][b:]
    )


def path_radix(m):
    """Cover the full low-field quotient together with the 131-way digit.

    JoinLabelWords.lean matches the low 120 bits only. Holding that residue
    fixed leaves at most 131 * ceil(2^120/m) possible siblings. Rounding up
    *before* multiplying changes the draft high radix only at m = 131,
    from 65536 to 65537. All four high blocks still fit 203 bytes.
    """
    capacity = 131 * (((1 << 120) + m - 1) // m)
    return (capacity + (1 << 104) - 1) >> 104


def layout(profile):
    """Pairs of (low strip bit width, high radix), least significant first."""
    fields = ([(92, 1), (121, 135)] + [(121, 131)] * 131 + [(120, 262)]
              + [(0, r) for r in (8, 3, 8, 5, 5)] + [(62, 190214365)]
              + [(101, 1263), (100, 1237), (100, 1233), (101, 1242)]
              + [(104, path_radix(m)) for m in path_moduli(profile)])
    assert len(fields) == 180
    assert sum(w for w, _ in fields) == LOW_BYTES * 8
    assert prod(h for _, h in fields) <= 1 << (HIGH_BYTES * 8)
    return fields


def reference_pack(profile, values):
    """Simple mathematical model, independent of the RV64 carry arithmetic."""
    if len(values) != 180:
        raise ValueError("expected 180 fields")
    low = high = 0
    for (w, h), v in reversed(list(zip(layout(profile), values))):
        if not 0 <= v < h << w:
            raise ValueError("wire digit out of range")
        low = (low << w) + (v % (1 << w))
        high = high * h + (v >> w)
    return low.to_bytes(LOW_BYTES, 'little') + high.to_bytes(HIGH_BYTES, 'little')


def pack() -> list[int]:
    a = Asm()
    a.li(9, 4)
    a.bgeu(10, 9, 'fail')
    a.li(3, FIELDS + 179*24)
    a.li(4, (SIG + LOW_BYTES) * 8)
    a.li(5, TEMP)
    a.addi(8, 5, 26*8)
    for label, begin, end in [('sig', SIG, SIG+LOW_BYTES+HIGH_BYTES), ('high', TEMP, TEMP+26*8)]:
        a.li(11, begin)
        a.li(12, end)
        a.label(label)
        a.sd(0, 11)
        a.addi(11, 11, 8)
        a.bne(11, 12, label)

    # Emit the four profile-dependent path schedules. The register pair
    # (x6,x7) holds the current width and high radix, x31 is the link.
    a.li(6, 104)
    for profile in range(4):
        if profile < 3:
            a.li(9, profile)
            a.bne(10, 9, 'next'+str(profile))
        last = None
        for w, h in reversed(layout(profile)[144:]):
            if h != last:
                a.li(7, h)
                last = h
            a.jump('digit', 31)
        a.jump('common')
        a.label('next'+str(profile))

    a.label('common')
    for i, (w, h) in reversed(list(enumerate(layout(0)[:144]))):
        if 2 <= i < 132:
            continue
        a.li(6, w)
        a.li(7, h)
        if i == 132:
            a.li(9, 131)
            a.label('marks')
        a.jump('digit', 31)
        if i == 132:
            a.addi(9, 9, -1)
            a.bne(9, 0, 'marks')
    # The high block starts at an unaligned address. Copy exactly 203 bytes.
    a.addi(11, 5, HIGH_BYTES)
    a.li(12, SIG + LOW_BYTES)
    a.label('copy')
    a.lbu(13, 5)
    a.emit((13 << 20) | (12 << 15) | 0x23)  # sb x13, 0(x12)
    a.addi(5, 5, 1)
    a.addi(12, 12, 1)
    a.bne(5, 11, 'copy')
    a.li(10, 1)
    a.jalr(0, 1)
    a.label('fail')
    a.li(10, 0)
    a.jalr(0, 1)

    # Split the unsigned triple into a low pair x11:x12 (little endian)
    # and a single high digit x14. Check for discarded bits before truncation.
    a.label('digit')
    for i in range(3):
        a.ld(11+i, 3, 8*i)
    a.addi(3, 3, -24)
    a.sub(15, 0, 6)  # -w, shift amounts are reduced modulo 64
    a.sltiu(16, 6, 64)
    a.beq(16, 0, 'wide')
    a.bne(13, 0, 'fail')
    a.srl(16, 12, 6)
    a.bne(16, 0, 'fail')
    a.srl(14, 11, 6)
    a.beq(6, 0, 'horner')  # nonces occupy only the high block
    a.sll(16, 12, 15)
    a.or_(14, 14, 16)
    a.sll(11, 11, 15)
    a.srl(11, 11, 15)
    a.li(12, 0)
    a.jump('insert')
    a.label('wide')
    a.srl(16, 13, 6)
    a.bne(16, 0, 'fail')
    a.srl(14, 12, 6)
    a.sll(16, 13, 15)
    a.or_(14, 14, 16)
    a.sll(12, 12, 15)
    a.srl(12, 12, 15)

    # Fill the low strip from the top down. At most three aligned words
    # intersect this digit. Never shift by 64 in the aligned case.
    a.label('insert')
    a.sub(4, 4, 6)
    a.andi(16, 4, 63)
    a.srli(17, 4, 6)
    a.slli(17, 17, 3)
    a.sll(18, 11, 16)
    a.sll(19, 12, 16)
    a.beq(16, 0, 'aligned')
    a.sub(20, 0, 16)
    a.srl(21, 11, 20)
    a.or_(19, 19, 21)
    a.srl(21, 12, 20)
    a.ld(22, 17, 16)
    a.or_(22, 22, 21)
    a.sd(22, 17, 16)
    a.label('aligned')
    for off, reg in ((0, 18), (8, 19)):
        a.ld(22, 17, off)
        a.or_(22, 22, reg)
        a.sd(22, 17, off)

    # H <- H * radix + digit, low limb first. mulhu gives the upper word
    # and sltu adds the carry from the lower word. x14 is the running carry.
    a.label('horner')
    a.bgeu(14, 7, 'fail')
    a.addi(16, 5, 0)
    a.label('limb')
    a.ld(17, 16)
    a.mul(18, 17, 7)
    a.mulhu(19, 17, 7)
    a.add(20, 18, 14)
    a.sltu(21, 20, 18)
    a.add(14, 19, 21)
    a.sd(20, 16)
    a.addi(16, 16, 8)
    a.bne(16, 8, 'limb')
    a.bne(14, 0, 'fail')
    a.jalr(0, 31)
    return a.finish()
