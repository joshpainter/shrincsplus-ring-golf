"""Smoke test the RV64 signer on a deterministic, public fixture.

The supplied runner must implement the rv-run interface documented in
docs/SignerImage2752Run.md. Hashing is SHA-256 for this test only.
"""
from argparse import ArgumentParser
from hashlib import sha256
import json
from pathlib import Path
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'generators'))
from pack_image_2752 import reference_pack
from sign_image_2752 import build, field, SAVED, STATE, PAID, PROFILE

SECRET = bytes(range(32))
MESSAGE = bytes(range(32,64))
EXPECTED = 'b9042044ad1f66e60feddacbcdc9faa0042650ac28e2ac49bf417116970fbb85'


def first_salt(left, right):
    """Independent direct computation of the first marked message.
    The fixture succeeds on its first paid visit, with empty history.
    """
    seed = sha256(bytes([2])+bytes(7)+SECRET[:16]+MESSAGE+bytes(8)).digest()
    masks = [(p >> 19)//5 % 75723 for p in (left,right)]
    for i in range(57662):
        salt = (int.from_bytes(seed,'little') + i) % (1 << 92)
        query = bytes([3])+bytes(7)+salt.to_bytes(16,'little')+MESSAGE+bytes(8)
        a,b,c,d = struct.unpack('<4Q', sha256(query).digest())
        b >>= 14
        if (c >> 2)//255**6 >= 16773 or (d >> 1)//255**6 >= 33546:
            continue
        q = b//87300939375*33546 + (d >> 1)//255**6
        group, token = divmod(q, 75723)
        if group >= 5713:
            continue
        r = ((a >> 18) & 127) + 128*(b % 39)
        r += 4992*(((a >> 25) & 15) + 16*(b//39 % 135)) + 10782720*(group % 29)
        # Four unequal rectangles of the message map, in stream order.
        for x,y,z,base in [(960,312,745,0),(32,312,820,0),
                           (960,100,820,312),(32,100,828,312)]:
            if r < x*y*z:
                leaf3 = base + r//(x*z)
                if token == masks[int(leaf3 < 256)]:
                    return i,salt
                break
            r -= x*y*z
    raise AssertionError('expected a marked message')


def run(runner, image_dir, work):
    sig, dump = work/'sig', work/'dump'
    args = [runner, 'sign', image_dir/'code.bin', image_dir/'data.bin',
            '--secret', SECRET.hex(), '--message', MESSAGE.hex(),
            '--out', sig, '--dump', dump]
    row = json.loads(subprocess.check_output(args))
    assert row['reason'] == 'success', row
    data = dump.read_bytes()
    signature = sig.read_bytes()
    assert len(data) == 2**24 and data[:32] == SECRET and data[48:80] == MESSAGE
    assert len(signature) == 2752 and data[80:2832] == signature
    assert sha256(signature).hexdigest() == EXPECTED

    def word(p, size=8):
        return int.from_bytes(data[p:p+size], 'little')
    n,salt = first_salt(word(SAVED+64,16), word(SAVED+96,16))
    assert n == 57661 and word(STATE) == n+1 and word(STATE+PAID) == 1
    profile = word(STATE+PROFILE)
    fields = [word(field(i),24) for i in range(180)]
    assert fields[0] == salt and profile == 2
    assert reference_pack(profile,fields) == signature
    return signature,row


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('runner', type=Path)
    parser.add_argument('--image', type=Path, help='also compare the supplied Lean export')
    args = parser.parse_args()
    with TemporaryDirectory() as d:
        temp = Path(d)
        words, payload, _ = build()
        code = struct.pack('<%dI' % len(words), *words)
        if args.image:
            assert (args.image/'code.bin').read_bytes() == code
            assert (args.image/'data.bin').read_bytes() == payload
        (temp/'code.bin').write_bytes(code)
        (temp/'data.bin').write_bytes(payload)
        one, two = temp/'first', temp/'repeat'
        one.mkdir()
        two.mkdir()
        first = run(args.runner.resolve(), temp, one)
        repeat = run(args.runner.resolve(), args.image or temp, two)
        assert first == repeat
        print(json.dumps(first[1], sort_keys=True))
        print('Repeated signature, salt stream and all raw wire fields agree.')


if __name__ == '__main__':
    main()
