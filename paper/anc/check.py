"""Recompute Appendix A with integer arithmetic. This does not prove exhaustiveness."""
import csv
from itertools import product
from pathlib import Path

def power(z, n):
    a, b = z
    x, y = 1, 0
    for _ in range(n):
        x, y = a*x - b*y, b*x + a*y
    return x, y

def norm(z):
    return z[0]**2 + z[1]**2

def inventory():
    # Equation (2). The norms of the three bases are 2, 5, 5 in some order.
    # No common nonunit can divide them since its norm would divide 2 and 5.
    for sign in (-1, 1):
        s, t, minus_s = (-2, sign), (-2, -sign), (2, -sign)
        for w in product((-1, 1), repeat=2):
            yield 3, 3, 4, s, t, w
            yield 3, 4, 3, minus_s, w, t
            yield 4, 3, 3, w, minus_s, t

def main():
    expected = set()
    for x, y, z, a, b, c in inventory():
        A, B, C = power(a, x), power(b, y), power(c, z)
        if (A[0] + B[0], A[1] + B[1]) != C or sorted(map(norm, (a,b,c))) != [2,5,5]:
            raise ValueError("Invalid generated solution")
        expected.add((x, y, z, *a, *b, *c, norm(A), norm(B), norm(C)))
    with Path(__file__).with_name("ordered-solutions.tsv").open(encoding="utf-8") as f:
        table = csv.reader(f, delimiter="\t")
        header = next(table)
        if header != "x y z a_re a_im b_re b_im c_re c_im N(a)^x N(b)^y N(c)^z".split():
            raise ValueError("Unexpected column labels")
        rows = [tuple(map(int, row)) for row in table]
    if len(rows) != 24 or len(expected) != 24 or set(rows) != expected:
        raise ValueError("The table does not match the 24 distinct ordered solutions in (2)")
    print("PASS: all 24 rows, equations, primitivity and power norms agree with (2).")
    print("For completeness of the classification see the Lean proof in Appendix C.")

if __name__ == "__main__":
    main()
