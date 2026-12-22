"""Write LeanBridge/LMFDB/EllipticCurves/CongruentNumberRank.lean: lower bounds for the rank of the
congruent number curves E_n : y^2 = x^3 - n^2 x, n <= 3000, from the generators listed in the LMFDB.

For each n with at least two listed generators the script writes `2 <= finrank`, and for each n with
at least three, `3 <= finrank`. Every point is checked on the curve, every x-coordinate in the
certificate is recomputed here, and for each one a witness that x, x - n or x + n is not a square is
searched again (a negative value, or a prime p with a*b not a square mod p for x = a/b). Lean checks
all of it again, so nothing computed here is trusted.

Input: a text file with one line per n, `n<TAB>[[x1,y1],[x2,y2],...]`, as in the LMFDB congruent
number data (file CN.MWgroup, https://www.lmfdb.org/EllipticCurve/Q/CongruentNumbers).

Usage: python scripts/congruent_number_rank.py CN.MWgroup.txt OUTPUT.lean
"""
import itertools
import math
import sys
from fractions import Fraction as F

PRIMES = [p for p in range(3, 2000) if all(p % k for k in range(2, math.isqrt(p) + 1))]


def is_square(q):
    q = F(q)
    return (q >= 0 and math.isqrt(q.numerator) ** 2 == q.numerator
            and math.isqrt(q.denominator) ** 2 == q.denominator)


def non_square_witness(q):
    """('neg',) if q < 0, ('p', p) if q = a/b with a*b not a square mod the prime p, else None."""
    q = F(q)
    if q < 0:
        return ("neg",)
    if is_square(q):
        return None
    a, b = q.numerator, q.denominator
    for p in PRIMES:
        if a % p and b % p and pow(a * b % p, (p - 1) // 2, p) == p - 1:
            return ("p", p)
    return None


def add_torsion_x(n, x, e):
    """x(P + (e, 0)) for P = (x, y), as `addTorsionX` in Rank.lean."""
    return (x ** 3 - n * n * x) / (x - e) ** 2 - x - e


def lit(q):
    q = F(q)
    s = str(abs(q.numerator)) if q.denominator == 1 else "%d / %d" % (abs(q.numerator), q.denominator)
    return "(%s%s : ℚ)" % ("-" if q < 0 else "", s)


def not_half(n, X):
    for k, e in enumerate((0, n, -n)):
        q = X - e
        w = non_square_witness(q)
        if not w:
            continue
        if w[0] == "neg":
            pf = "not_isSquare_of_neg' (by norm_num [addTorsionX])"
        else:
            pf = ("not_isSquare_of_not_isSquare_zmod (%d) %d (by norm_num [addTorsionX]) (by norm_num) %d "
                  "(by decide)" % (q.numerator, q.denominator, w[1]))
        return ["Or.inl (%s)", "Or.inr (Or.inl (%s))", "Or.inr (Or.inr (%s))"][k] % pf
    raise ValueError("no witness for x = %s (n = %d)" % (X, n))


def cert(n, x):
    if x in (0, n, -n):
        raise ValueError("2-torsion")
    parts = (["by norm_num", "by norm_num", "by norm_num", not_half(n, x)]
             + [not_half(n, add_torsion_x(n, x, e)) for e in (0, n, -n)])
    return "⟨" + ",\n      ".join(parts) + "⟩"


def slope(a, b, u, v):
    return (b - v) / (a - u)


def thm2(n, P1, P2):
    (x1, y1), (x2, y2) = P1, P2
    x3 = slope(x1, y1, x2, y2) ** 2 - x1 - x2
    return """
/-- `E_{n}` has rank at least `2`: `({x1}, {y1})` and `({x2}, {y2})` are independent. -/
theorem two_le_finrank_congruentNumberCurve_{n} :
    2 ≤ Module.finrank ℤ (congruentNumberCurve ({n} : ℚ)).toAffine.Point := by
  simpa using two_le_finrank_congruentNumberCurve_of_certificate (n := {n})
    (x₁ := {X1}) (y₁ := {Y1}) (x₂ := {X2}) (y₂ := {Y2})
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    {c1}
    {c2}
    {c3}
""".format(n=n, x1=x1, y1=y1, x2=x2, y2=y2, X1=lit(x1), Y1=lit(y1), X2=lit(x2), Y2=lit(y2),
           c1=cert(n, x1), c2=cert(n, x2), c3=cert(n, x3))


def thm3(n, P):
    (x1, y1), (x2, y2), (x3, y3) = P
    X12 = slope(x1, y1, x2, y2) ** 2 - x1 - x2
    Y12 = slope(x1, y1, x2, y2) * (x1 - X12) - y1
    if Y12 ** 2 != X12 ** 3 - n * n * X12 or X12 == x3:
        raise ValueError("bad sum")
    x13 = slope(x1, y1, x3, y3) ** 2 - x1 - x3
    x23 = slope(x2, y2, x3, y3) ** 2 - x2 - x3
    x123 = slope(X12, Y12, x3, y3) ** 2 - X12 - x3
    return """
/-- `E_{n}` has rank at least `3`. -/
theorem three_le_finrank_congruentNumberCurve_{n} :
    3 ≤ Module.finrank ℤ (congruentNumberCurve ({n} : ℚ)).toAffine.Point := by
  simpa using three_le_finrank_congruentNumberCurve_of_certificate (n := {n})
    (x₁ := {X1}) (y₁ := {Y1}) (x₂ := {X2}) (y₂ := {Y2}) (x₃ := {X3}) (y₃ := {Y3})
    (X₁₂ := {XA}) (Y₁₂ := {YA})
    {nn}
    {c1}
    {c2}
    {c3}
    {c12}
    {c13}
    {c23}
    {c123}
""".format(n=n, X1=lit(x1), Y1=lit(y1), X2=lit(x2), Y2=lit(y2), X3=lit(x3), Y3=lit(y3), XA=lit(X12),
           YA=lit(Y12), nn=" ".join(["(by norm_num)"] * 10), c1=cert(n, x1), c2=cert(n, x2),
           c3=cert(n, x3), c12=cert(n, X12), c13=cert(n, x13), c23=cert(n, x23), c123=cert(n, x123))


def generators(path):
    out = {}
    for line in open(path, encoding="utf-8"):
        a, b = line.rstrip("\n").split("\t")
        s = b.strip()[1:-1]
        pts = []
        for part in s.split("],[") if s else []:
            x, y = part.strip("[]").split(",")
            pts.append((F(x), F(y)))
        n = int(a)
        for x, y in pts:
            assert y * y == x ** 3 - n * n * x, (n, x, y)
        out[n] = pts
    return out


HEADER = """import LeanBridge.ForMathlib.AlgebraicGeometry.EllipticCurve.CongruentNumber.Rank

/-!
# Lower bounds for the rank of the congruent number curves up to 3000

For each `n ≤ 3000` for which the LMFDB congruent number data (file `CN.MWgroup`) lists at least two
generators of `E_n(ℚ)`, `two_le_finrank_congruentNumberCurve_n` proves that the rank is at least `2`,
and for `n = 1254, 2605, 2774`, where it lists three, `three_le_finrank_congruentNumberCurve_n` proves
that it is at least `3`. The points are the generators listed there; each certificate is checked by
`two_le_finrank_congruentNumberCurve_of_certificate` and `three_le_finrank_congruentNumberCurve_of_certificate`.

This file is generated by `scripts/congruent_number_rank.py`.
-/

open WeierstrassCurve Affine

namespace WeierstrassCurve
"""


def main():
    gens = generators(sys.argv[1])
    two, three, failed = [], [], []
    for n in sorted(gens):
        pts = gens[n]
        if len(pts) >= 2:
            for i, j in itertools.combinations(range(len(pts)), 2):
                try:
                    two.append(thm2(n, pts[i], pts[j]))
                    break
                except (ValueError, ZeroDivisionError):
                    continue
            else:
                failed.append((n, 2))
        if len(pts) >= 3:
            for perm in itertools.permutations(range(len(pts)), 3):
                try:
                    three.append(thm3(n, [pts[k] for k in perm]))
                    break
                except (ValueError, ZeroDivisionError):
                    continue
            else:
                failed.append((n, 3))
    with open(sys.argv[2], "w", encoding="utf-8", newline="\n") as f:
        f.write(HEADER + "".join(two) + "".join(three) + "\nend WeierstrassCurve\n")
    print("rank >= 2:", len(two), "rank >= 3:", len(three), "failed:", failed)


if __name__ == "__main__":
    main()
