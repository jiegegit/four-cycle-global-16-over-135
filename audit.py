"""Independent exact certificate for the four-cycle gap inequality (Python 3)."""

from collections import Counter
from fractions import Fraction
from itertools import permutations
from hashlib import sha256
from math import comb
from platform import python_version


class Poly(dict):
    """Integer polynomials in y[0], ..., y[4], keyed by ordinary exponent tuples."""

    def __add__(self, other):
        if not isinstance(other, Poly):
            other = ONE * other
        result = self.copy()
        for exponent, coefficient in other.items():
            result[exponent] = result.get(exponent, 0) + coefficient
            if result[exponent] == 0:
                del result[exponent]
        return Poly(result)

    __radd__ = __add__

    def __sub__(self, other):
        return self + other * -1

    def __mul__(self, other):
        if isinstance(other, int):
            return Poly({e: other * c for e, c in self.items()}) if other else Poly()
        result = {}
        for (a, b, c, d, e), left in self.items():
            for (f, g, h, i, j), right in other.items():
                key = (a + f, b + g, c + h, d + i, e + j)
                result[key] = result.get(key, 0) + left * right
        return Poly({key: val for key, val in result.items() if val})

    __rmul__ = __mul__

    def at(self, y):
        return sum(c * product(value ** power for value, power in zip(y, e))
                   for e, c in self.items())


def power_key(i, n):
    return tuple(n if k == i else 0 for k in range(5))


def product(values):
    answer = 1
    for value in values:
        answer *= value
    return answer


ONE = Poly({(0, 0, 0, 0, 0): 1})
Y = [Poly({power_key(i, 1): 1}) for i in range(5)]


def cleared_gap(L, a):
    # u_i=(1+p_i)/2 solves u_i+q_i u_(i+1)=1.
    # V/F=sum_i u_i from winding this affine equation around once.
    l2 = L * L
    l3 = l2 * L
    l4 = l2 * l2
    F = l4 - product(a)
    V = 4 * l4 - l3 * sum(a)
    V += l2 * sum(a[i] * a[(i+1) % 4] for i in range(4))
    V -= L * sum(product(a[(i+j) % 4] for j in range(3)) for i in range(4))

    # U=product(L+a_i), Uprime is its formal L derivative with a_i held fixed.
    # Uprime/U=sum_i 1/(L+a_i).  D=2*(L*Uprime/U-V/F).
    U, Uprime = ONE, Poly()
    for ai in a:
        term = L + ai
        Uprime, U = Uprime * term + U, U * term

    W = sum((a[i] - a[(i+1) % 4]) * (a[i] - a[(i+1) % 4]) for i in range(4))
    return 270 * l2 * (L * Uprime * F - V * U) - 16 * W * F * U


def check_exact_point(h, L, a, y):
    # Independent rational solution via Gaussian elimination of the four original equations.
    scale = L.at(y)
    q = [Fraction(ai.at(y), scale) for ai in a]
    rows = []
    for i, qi in enumerate(q):
        row = [Fraction(0)] * 5
        row[i], row[(i+1) % 4], row[-1] = 1, qi, 1-qi
        rows.append(row)
    for i in range(4):
        pivot = rows[i][i]
        rows[i] = [Fraction(x, pivot) for x in rows[i]]
        for j in range(4):
            if j != i:
                coeff = rows[j][i]
                rows[j] = [x - coeff*v for x, v in zip(rows[j], rows[i])]
    D = sum((1-qi)/(1+qi) - row[-1] for qi, row in zip(q, rows))
    R = sum((q[i]-q[(i+1) % 4])**2 for i in range(4))
    expected = (scale**10 * (1-product(q)) * product(1+qi for qi in q) * (135*D-16*R))
    if expected != h.at(y):
        raise ValueError(("Gaussian check failed", q))


def main():
    rows_for_digest = []
    counts = Counter()
    all_pure = {i: set() for i in (1, 2, 3)}
    low, high = None, 0
    # order[k] labels the site occupied by the kth smallest entry.
    for order in permutations(range(4)):
        for wider, narrower in ((1,3), (3,1)):
            spacing = Y.copy()
            spacing[wider] += spacing[narrower]
            L = 2 * sum(spacing)
            a = [None] * 4
            for k, site in enumerate(order):
                a[site] = sum(spacing[:k+1])
            h = cleared_gap(L, a)
            if not all(sum(e) == 10 and v > 0 for e, v in h.items()):
                raise ValueError(("degree or sign", order, wider))
            if any(e[1] == e[2] == e[3] == 0 for e in h):
                raise ValueError(("nonzero on constant face", order, wider))
            for i in all_pure:
                c = h.get(power_key(i, 10), 0)
                if c <= 0:
                    raise ValueError(("missing strict gap", order, wider, i))
                all_pure[i].add(c)
            low = min(h.values()) if low is None else min(low, min(h.values()))
            high = max(high, max(h.values()))
            ranks = ''.join(str(order.index(site)) for site in range(4))
            half = int(wider == 3)
            for e, c in h.items():
                exponents = ','.join(map(str, e))
                rows_for_digest.append(f"{ranks}/{half}/{exponents}/{c}\n".encode('ascii'))
            counts[len(h)] += 1
            check_exact_point(h, L, a, (1,2,3,4,5))
            check_exact_point(h, L, a, (2,0,1,0,0))
    print("Python", python_version())
    print("Sorted coefficient rows, SHA-256:",len(rows_for_digest), sha256(b"".join(sorted(rows_for_digest))).hexdigest())
    print("PASS charts:", sum(counts.values()), "; nonzero terms -> charts:", dict(sorted(counts.items())))
    print("Total degree: 10; possible monomials per chart:", comb(14,4))
    print("Min/max nonzero coefficient:", low, high)
    for i, values in all_pure.items():
        print(f"Coefficients of y{i}^10:", sorted(values))
    print("Constant face: identically zero on all 48 charts.")
    print("Cross-check from original four equations using rational Gaussian elimination: 96/96.")


if __name__ == "__main__":
    main()

