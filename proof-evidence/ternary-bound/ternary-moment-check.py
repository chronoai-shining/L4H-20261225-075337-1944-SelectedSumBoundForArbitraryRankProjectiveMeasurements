from collections import Counter
from fractions import Fraction as Q
from itertools import product


def identity(d):
    return tuple(tuple(Q(i == j) for j in range(d)) for i in range(d))


def add(A, B):
    return tuple(tuple(a + b for a, b in zip(left, right)) for left, right in zip(A, B))


def scale(a, A):
    return tuple(tuple(a * x for x in row) for row in A)


def multiply(A, B):
    cols = tuple(zip(*B))
    return tuple(tuple(sum(a * b for a, b in zip(row, col)) for col in cols) for row in A)


def trace(A):
    return sum(row[i] for i, row in enumerate(A))


def rank_one(v):
    return tuple(tuple(a * b for b in v) for a in v)


def projections(v, groups):
    d = len(v)
    I = identity(d)
    H = add(I, scale(Q(-2, sum(x*x for x in v)), rank_one(v)))
    Z = scale(0, I)
    result = []
    for group in groups:
        P = Z
        for i in group:
            P = add(P, rank_one(tuple(row[i] for row in H)))
        assert multiply(P, P) == P
        result.append(P)
    assert add(add(result[0], result[1]), result[2]) == I
    return result


def crossing(A, B):
    AB = multiply(A, B)
    return trace(multiply(AB, AB))


def check(PVMs):
    k, d = len(PVMs), len(PVMs[0][0])
    I = identity(d)
    allCentered = [[add(scale(3, p), scale(-1, I)) for p in setting] for setting in PVMs]
    correction = sum(
        2 + sum(crossing(a, b) for a, b in product(allCentered[i], allCentered[j])) / (9*d)
        for i in range(k) for j in range(i)
    )
    assert correction >= 0
    terms = [Q(0)] * 6
    for selected in product(*allCentered):
        S = scale(0, I)
        for A in selected:
            S = add(S, A)
        power = I
        for i in range(6):
            terms[i] += trace(power)
            power = multiply(power, S)
    moments = [value / (3**k*d) for value in terms]
    expected = [1, 0, 2*k, 2*k, 6*k*k+2*correction, 10*k*k+10*correction]
    assert moments == expected, (moments, expected)
    print(f'k={k}, d={d}, moment correction={correction}, exact moments={moments}')


def cyclic_types():
    for length, copies in [(4, 2), (5, 2)]:
        counts = Counter()
        for word in product('AB', repeat=length):
            if word.count('B') == copies:
                pair_adjacent = any(word[i] == word[(i+1) % length] == 'B' for i in range(length))
                counts['adjacent B' if pair_adjacent else 'separated B'] += 1
        print(length, dict(counts))
        expected = {4: (4, 2), 5: (5, 5)}
        assert (counts["adjacent B"], counts["separated B"]) == expected[length]


if __name__ == '__main__':
    cyclic_types()
    check([projections(v, ((0,), (1,), (2,))) for v in [(1,0,0), (1,2,1), (2,5,1), (3,1,2)]])
    check([
        projections((1,2,3,4), ((0,1), (2,), (3,))),
        projections((2,1,1,3), ((0,1,2), (), (3,))),
        projections((3,0,1,2), ((0,), (1,2,3), ())),
        projections((1,1,0,2), ((), (0,), (1,2,3))),
    ])
