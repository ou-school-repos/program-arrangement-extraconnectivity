# A uniform sublinear-parameter bound for extra-connectivity

This note records a general consequence of the fault-resilience theorem of
Cheng, Lipták, and Yuan, together with the partial-star cut proved in this
project. It is a baseline theorem, not a new exact formula for all parameters.
The possible novelty of the growing-parameter formulation needs a separate
literature check.

Write `m = n-k` and `t = g+1`. For `m >= 2`, the cited fault theorem says that
deleting at most

```text
f(t,k,m) = (t(k-2) + 2 - t^2/2) m
```

vertices leaves the arrangement graph connected, or leaves one large component
and other components whose total size is at most `t-1`. (The published theorem
uses `r` for `t`; its assumptions include `n-1 > k >= 2`.)

## Corollary for extra-connectivity

Assume `k >= 3`, `m >= 2`, and `1 <= t <= km+1`. Then

```text
max(0, floor(f(t,k,m)) + 1) <= kappa_(t-1)(A(k+m,k)) <= t k m.
```

For the lower bound, suppose a `(t-1)`-extra cut had size at most `f`. By the
fault theorem, its deletion leaves either a connected graph, contradicting that
it is a cut, or one large component and other components of total size at most
`t-1`. Every surviving component of a `(t-1)`-extra cut has at least `t`
vertices. Since the cut is disconnected, at least one component lies outside the
large component, giving at least `t` vertices among the other components, a
contradiction. Thus every valid cut has integer size strictly larger than `f`,
hence at least `floor(f)+1`.

For the upper bound, take a partial star consisting of a center and `t-1` of its
`km` neighbors. The residual-component theorem in
[`star-residual-connectivity.md`](star-residual-connectivity.md) makes its
external boundary a valid `(t-1)`-extra cut: the two residual components have
sizes at least `t`. Its boundary is contained in the union of the `t`
neighborhoods of its vertices, each of size `km`, so its size is at most
`t*k*m`.

## Growing thresholds

Whenever `f(t,k,m) >= 0`, division by `t*k*m` gives

```text
1 - 2/k - t/(2k) + 2/(t*k)
    < kappa_(t-1)(A(k+m,k)) / (t*k*m) <= 1.
```

Consequently, for any sequence `k -> infinity`, any `t=t(k) >= 1` with `t=o(k)`,
and any `m=m(k) >= 2`,

```text
kappa_(t-1)(A(k+m,k)) = (1-o(1)) * t*k*m.
```

The estimate is uniform in `m >= 2`; the relative error in the lower bound does
not depend on `m`. The condition `t <= km+1` needed for the partial-star upper
bound is automatic eventually when `m >= 2` and `t=o(k)`.

This is an asymptotic theorem, not the desired exact phase diagram. Its
mathematical input is the published fault-resilience theorem; the deduction
above is self-contained once that theorem and the project's partial-star
residual theorem are accepted. It gives a concrete general target for an
independent proof or Lean formalization of the fault-resilience statement.

## Reference

E. Cheng, L. Lipták, and A. Yuan, “Linearly many faults in arrangement graphs,”
_Networks_ 61 (2013), 281–289,
[doi:10.1002/net.21476](https://doi.org/10.1002/net.21476). The article states
the fault threshold and the small-component conclusion in Theorem 4.1.
