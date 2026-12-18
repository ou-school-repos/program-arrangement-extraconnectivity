"""Check: E(2^(k+1)-1) - (E(a1)+E(a2)+a2) + E(u)+E(u+1) = k*u,
a1 = 2^k+u, a2 = 2^k-1-u, 0<=u<=2^(k-1); and that the deficit is >0 for u>=1."""


def E(n):
    return sum(bin(j).count("1") for j in range(n))


bad = 0
for k in range(2, 11):
    for u in range(0, 2 ** (k - 1) + 1):
        a1, a2 = 2**k + u, 2**k - 1 - u
        d = E(2 ** (k + 1) - 1) - (E(a1) + E(a2) + a2)
        if d + E(u) + E(u + 1) != k * u:
            bad += 1
            print("identity fails", k, u)
        if u >= 1 and d <= 0:
            bad += 1
            print("deficit positive for u>=1 fails", k, u, d)
        if (d == 0) != (u == 0):
            bad += 1
            print("deficit zero iff u=0 fails", k, u, d)
print("violations:", bad)
raise SystemExit(1 if bad else 0)
