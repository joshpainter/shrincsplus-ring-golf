"""FTS owners -> HT0 offers, sharing the RV64 tree search with keygen.

The caller supplies the 16, 32 or 64 lists of actual FTS owner roots. At
0x80000 + 32*(owner*capacity+i) each holds a 128-bit value followed by
two 32-bit child pointers. This routine leaves the source records intact.
It does not generate or replace the FTS roots.
"""
from __future__ import annotations

from ht3_image_2752 import (
    Asm, _ports, _read, _pair, _batch, _offer,
    START, END, LIMIT, MOD, LEFT, PARENT, STEP, HEADER, TRIPLE, OUT, USED, STOP,
)

ROOTS = 0x80000
STATE = 0x100000
FRAMES = 0x101000
ENTRIES = 0x104000
OFFERS = 722181


def profile(h):
    """Uniform2754.Shortage.profile, excluding the two in-owner levels."""
    if h not in (4, 5, 6):
        raise ValueError("owner height must be 4, 5 or 6")
    return [(128, 9667), (512, 2319), (512, 1183)] + {
        4: [(256, 616)],
        5: [(16, 162), (256, 274)],
        6: [(16, 162), (16, 77), (256, 211)],
    }[h]


def _owner_frames(a, h):
    rows = profile(h)
    n = 1 << h
    assert ROOTS + 32*n*rows[-1][1] <= STATE
    assert STATE + 128 <= FRAMES and FRAMES + 2*n*64 <= ENTRIES
    assert FRAMES % 128 == 0  # the shared walk finds a sibling by flipping bit 6
    slots = sum((2 << d)*cap for d, (_, cap) in enumerate(rows))
    assert ENTRIES + slots*72 <= 0xfcf000

    # One 64-byte frame per heap node. The root only offers, never stores.
    a.li(6, FRAMES + 64)
    a.addi(4, 6)
    a.li(8, 1)
    a.li(9, ENTRIES)
    a.li(13, FRAMES)
    a.li(14, ROOTS)
    for d in range(h+1):
        cap = rows[d-1][1] if d else 0
        m = rows[d][0] if d < h else 0
        a.li(15, m)
        a.li(16, 32*cap)
        a.li(17, 4*cap)
        if d < h:
            a.li(18, (6 << 8) + ((h-1-d) << 28))
            a.li(19, 1 << 16)
        row = ('owners', d)
        a.label(row)
        a.sw(9, 4, START)
        a.sw(9, 4, END)
        a.add(9, 9, 16)
        a.sw(9, 4, LIMIT)
        a.add(9, 9, 16)  # space for a second run up to the same cap
        a.sw(9, 4, OUT)
        a.sw(9, 4, USED)
        a.add(9, 9, 17)
        a.sw(9, 4, STOP)
        a.add(9, 9, 17)
        a.sw(15, 4, MOD)
        a.srli(20, 8, 1)
        a.slli(20, 20, 6)
        a.add(20, 20, 13)
        a.sw(20, 4, PARENT)
        a.sd(0, 4, STEP)
        if d < h:
            a.slli(20, 8, 7)
            a.add(20, 20, 13)
            a.sw(20, 4, LEFT)
            a.sd(18, 4, HEADER)
            a.add(18, 18, 19)
        else:
            a.sw(0, 4, LEFT)
            a.sw(14, 4, TRIPLE)
            a.add(14, 14, 16)
        a.addi(4, 4, 64)
        a.addi(8, 8, 1)
        a.sltiu(20, 8, 2 << d)
        a.bne(20, 0, row)
    a.addi(4, 6)
    a.li(7, 0)
    a.li(26, 0)
    a.li(27, 131)
    a.li(28, FRAMES+(2*n-1)*64)


def _owner_tip(a):
    """Reveal the next precomputed root. Keep its path links and check twins."""
    a.label('tip')
    a.lwu(8, 4, END)
    a.lwu(9, 4, START)
    a.sub(13, 8, 9)
    a.lwu(14, 4, TRIPLE)
    a.add(14, 14, 13)
    for i, r in enumerate((15, 16, 17)):
        a.ld(r, 14, 8*i)
        a.sd(r, 8, 8*i)
    a.andi(18, 15, 255)  # deepest owner join always uses modulus 256
    a.sw(18, 8, 24)
    a.sw(0, 8, 28)
    a.label('tip_twins')
    a.beq(9, 8, 'tip_saved')
    a.ld(18, 9)
    a.bne(18, 15, 'tip_older')
    a.ld(18, 9, 8)
    a.bne(18, 16, 'tip_older')
    a.li(26, 1)
    a.sw(26, 9, 28)
    a.sw(26, 8, 28)
    a.jump('tip_saved')
    a.label('tip_older')
    a.addi(9, 9, 32)
    a.jump('tip_twins')
    a.label('tip_saved')
    a.addi(8, 8, 32)
    a.sw(8, 4, END)
    a.beq(7, 0, 'resume')
    a.jump('seek')


def owner_tree(h, callback) -> list[int]:
    """Emit a position-independent tree with an absolute HT0 offer callback.

    Enter via x1 with the 37-bit position in x11. At the callback x11 is
    the position, x12/x13 and x15/x16 the two children, x1 the continuation.
    x2 must be preserved. Return x10 = 0 for a miss, 1 for a selected pair
    (pointers in x17, x18), or 4 to propagate a stop from the callback.
    """
    if callback is None:
        raise ValueError("HT0 offer callback is required")
    a = Asm()
    a.li(3, STATE)
    a.sd(1, 3)
    a.sd(11, 3, 8)
    a.li(8, OFFERS)
    a.sw(8, 3, 16)
    _ports(a)
    _owner_frames(a, h)
    _read(a)
    _owner_tip(a)
    _pair(a)
    _batch(a, False)
    _offer(a, callback, STATE)
    return a.finish()
