"""Exact finite-chain cross-checks, using only the Python standard library."""

from fractions import Fraction as F
from math import comb, factorial
from platform import python_version


def inverse_det(matrix):
    n = len(matrix)
    rows = [row[:] + [F(i == j) for j in range(n)] for i, row in enumerate(matrix)]
    determinant = F(1)
    for j in range(n):
        p = next(i for i in range(j, n) if rows[i][j])
        if p != j:
            rows[j], rows[p] = rows[p], rows[j]
            determinant = -determinant
        pivot = rows[j][j]
        determinant *= pivot
        rows[j] = [x / pivot for x in rows[j]]
        for i in range(n):
            if i != j and (v := rows[i][j]):
                rows[i] = [x - v*y for x, y in zip(rows[i], rows[j])]
    return [row[n:] for row in rows], determinant


def matvec(mat, vec):
    return [sum(x*y for x, y in zip(row, vec)) for row in mat]


def joint_moments(N, r, a, order):
    n = N - 1
    Q = [[F(0)] * n for _ in range(n)]
    for i in range(n):
        Q[i][r-1] += 1-2*a
        for j in (i-1, i+1):
            if 0 <= j < n:
                Q[i][j] += a
    b = [F(0)] * n
    b[-1] = a
    inverse, det = inverse_det([[F(i == j)-Q[i][j] for j in range(n)] for i in range(n)])
    moments = [matvec(inverse, b)]
    for k in range(1, order+1):
        earlier = [sum(comb(k, j)*moments[j][i] for j in range(k)) for i in range(n)]
        rhs = [x+y for x, y in zip(b, matvec(Q, earlier))]
        moments.append(matvec(inverse, rhs))
    return moments, det


def first_term(samples, scale):
    """For P(t/scale) at t=1,2,..., recover the first nonzero term of P(a).

    Newton bases are binomial(t-1,j). Each coefficient of t^v is
    multiplied by scale^v on changing back to a.
    """
    differences = samples[:]
    coefficients = [F(0)] * len(samples)
    basis = [F(1)]
    for j in range(len(samples)):
        for i, coefficient in enumerate(basis):
            coefficients[i] += differences[0]*coefficient
        differences = [b-a for a, b in zip(differences, differences[1:])]
        # Multiply the basis by (t-1-j)/(j+1).
        following = [F(0)] * (len(basis)+1)
        for i, coefficient in enumerate(basis):
            following[i] -= coefficient
            following[i+1] += coefficient/(j+1)
        basis = following
    v = next(i for i, c in enumerate(coefficients) if c)
    return v, coefficients[v]*scale**v


def predicted_joint(N, i, r, k):
    d, b = N-i, N-r
    m, c = min(b, r), 1 + int(b == r)
    terms = [(d, F(d**k)), (b-(k+1)*m, F(factorial(k), c**(k+1)))]
    v = min(e for e, _ in terms)
    return v, sum(s for e, s in terms if e == v)


def check_family(N, r, order):
    n = N-1
    # D=det(I-Q) has degree <=n. D^(k+1)*M_k is a polynomial
    # of degree <=(k+1)n by the adjugate formula and the moment recurrence.
    degree = (order+1)*n
    scale = 2*(degree+2)
    data = [joint_moments(N, r, F(t, scale), order) for t in range(1, degree+2)]
    det_v, det_c = first_term([det for _, det in data[:n+1]], scale)
    for k in range(order+1):
        count = (k+1)*n+1
        for i in range(1, N):
            values = [mom[k][i-1]*det**(k+1) for mom, det in data[:count]]
            v, c = first_term(values, scale)
            actual = (v-(k+1)*det_v, c/det_c**(k+1))
            expected = predicted_joint(N, i, r, k)
            if actual != expected:
                raise AssertionError((N, i, r, k, actual, expected))


def main():
    print(f"Python {python_version()}, fractions.Fraction, no simulation")
    for a in (F(1, 4), F(1, 10), F(1, 100)):
        means = []
        for r in (1, 2, 3):
            moments, _ = joint_moments(4, r, a, 1)
            h, g = (row[-1] for row in moments)
            means.append(g/h)
        left, middle, right = means
        if (right-left, middle-right) != ((1-2*a)/(a*(1-a)),
                (1-2*a)**2*(1+a)/(2*a*a*(1-a))):
            raise AssertionError((a, means))
        print(f"N=4, i=3, a={a}: means(r=1,2,3) = {', '.join(map(str, means))}")
    total = 0
    for N in range(2, 10):
        for r in range(1, N):
            check_family(N, r, 3)
        total += 4*(N-1)**2
        print(f"N={N}: checked all i,r and k=0..3 by exact polynomial interpolation")
    print(f"PASS: {total} joint-moment leading exponents and coefficients")


if __name__ == "__main__":
    main()
