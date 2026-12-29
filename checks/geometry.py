"""Exact finite tests of the two-scale distances and scalar interpolation."""
from fractions import Fraction as F
from itertools import combinations, product


def require(condition):
    if not condition:
        raise ArithmeticError("finite geometry test failed")


def configurations(widths, alpha):
    flips = []
    for width in widths:
        h = alpha * width
        require(h.denominator == 1)
        flips.append([sum(1 << i for i in bits)
                      for bits in combinations(range(width), int(h))])
    return list(product(*flips))


def distances():
    # The p-th power of a row's distance, divided by (2R)^p/d.
    def cost(row, negate):
        fraction = sum(F((mask ^ ((1 << m) - 1 if negate else 0)).bit_count(), m)
                       for m, mask in zip(widths, row)) / len(widths)
        return fraction ** (p // 2)

    # The third example has exactly the widths and flip fraction in Figure 1.
    count = 0
    for widths, alpha in [((2, 4), F(1, 2)), ((4, 4), F(1, 4)),
                          ((4, 8, 4), F(1, 4))]:
        rows = configurations(widths, alpha)
        for p in (4, 6, 10):
            costs = [(cost(row, False), cost(row, True)) for row in rows]
            for d in (2, 3, 7):
                # Every possible row occurs. The formula is additive across rows.
                baseline = [c[0] for c in costs]
                require(set(baseline) == {alpha ** (p // 2)})
                for _, complementary in costs:
                    target = ((1 - alpha) ** (p // 2) + (d - 1) * alpha ** (p // 2)) / d
                    require((complementary + (d - 1) * baseline[0]) / d == target)
                    count += 1
    print(count, "fixed-distance row comparisons")


def cutoff(t):
    return max(0, min(2*t - 1, 2 - t))


def hat(x, delta):
    u = max(abs(x) / delta - 1, F(0)) * (-1 if x < 0 else 1)
    j = u // 1
    return {j: 1 - (u - j), j+1: u - j}


def interpolation():
    # Check the scalar signed form for rational pairs, including pairs near zero.
    # Only annuli with 1/4 <= |a-b|/r <= 3 can contribute.
    values = [F(n, 13) for n in range(-7, 8)] + [F(1, 4096), -F(1, 4096)]
    count = 0
    for q, delta in product((3, 4, 7), (F(1, 64), F(1, 512))):
        def kernel(t):
            return abs(t)**q * cutoff(abs(t))

        # Lipschitz bound on [-2,2], extended by zero.
        lip = q * 2**(q-1) + 2**(q+1)
        for a, b in combinations(values, 2):
            size = abs(a - b)
            base = F(1)
            while base > size:
                base /= 2
            while 2*base <= size:
                base *= 2
            exact = F(0)
            for scale in (base * F(2)**j for j in range(-2, 4)):
                u, v = a/scale, b/scale
                ha, hb = hat(u, delta), hat(v, delta)
                require(sum(ha.values()) == sum(hb.values()) == 1)
                support = set(ha) | set(hb)
                diff = {j: ha.get(j, 0) - hb.get(j, 0) for j in support}
                form = -sum(di*dj*kernel(delta*(i-j)) for i, di in diff.items()
                            for j, dj in diff.items())/2
                cross = sum(h*k*kernel(delta*(i-j)) for i, h in ha.items()
                            for j, k in hb.items())
                require(form == cross)
                require(abs(form-kernel(u-v)) <= 4*delta*lip)
                if not F(1, 4) <= abs(u-v) <= 3:
                    require(form == 0)
                exact += scale**q * kernel(u-v)
                count += 1
            require(exact == size**q)
    print(count, "signed interpolation and annulus comparisons")


if __name__ == "__main__":
    distances()
    interpolation()
