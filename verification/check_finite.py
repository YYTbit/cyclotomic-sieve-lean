"""Exhaust the finite covering problem independently of Lean. Python 3.9 or later."""
from itertools import combinations
from math import isqrt

def least_cover(t):
    # Translation symmetry allows us to require zero among the shifts.
    masks = [sum(1 << ((v + x) % 19) for x in (0, 1, t)) for v in range(19)]
    for n in (7, 8):
        for shifts in combinations(range(1, 19), n - 1):
            mask = masks[0]
            for i in shifts:
                mask |= masks[i]
            if mask == (1 << 19) - 1:
                return n, (0,) + shifts
    raise AssertionError(t)

def main():
    assert all(457 % d for d in range(2, isqrt(457) + 1))
    cert = {3: 16, 7: 215, 9: 256}
    assert set(cert) == {t for t in range(19) if (t**3 - 3*t + 1) % 19 == 0}
    for t, y in cert.items():
        assert y != 1 and pow(y, 19, 457) == 1
        assert (1 + y + pow(y, t, 457)) % 457 == 0
    # Nonzero unequal differences allow normalization of any triple to 0,1,t.
    # Six shifts never cover because 6 * 3 < 19.
    print("t   minimum   one optimal set of shifts")
    eight = []
    for t in range(2, 19):
        n, shifts = least_cover(t)
        if n == 8:
            eight.append(t)
        print(f"{t:2d}     {n}       {shifts}")
    assert all(t in eight for t in cert)
    assert len(eight) > 0 and all(t != 18 for t in eight)
    print("Cubic certificates verified. All 17 normalized shapes checked.")

if __name__ == "__main__":
    main()
