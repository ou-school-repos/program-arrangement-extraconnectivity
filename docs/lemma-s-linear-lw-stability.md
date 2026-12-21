# Lemma S: status and the Hölder replacement

## The sampled K=3 proposal

Let `S` be a finite set of triples, `R = |S|`, and

```text
E = sum_c |pi_{-c}(S)| - sigma_3(R).
```

For each coordinate `c`, slice by its value. If `S_{c,t}` is the planar section
at value `t`, define

```text
delta_c = |pi_{-c}(S)| + sum_t sigma_2(|S_{c,t}|) - sigma_3(R).
```

The sampled proposal was

```text
E <= 2 * (delta_1 + delta_2 + delta_3) + 1.
```

The constant pair `(2, 1)` is supported by the `lemS` experiment in
`src/lq_rook_delta_check.cpp`: 99,085 generated sets were retained, the maximum
observed ratio `E / sum delta_c` was `2.000`, and the maximum observed
`E - 2 sum delta_c` was `1`. This is finite sampled evidence, not a proof for
all `K = 3` sets.

## Exact reduction to section defects

For every coordinate `c`, the slicing identity is exact:

```text
E = delta_c + sum_t Delta_2(S_{c,t}),
```

where `Delta_2(T) = |pi_1(T)| + |pi_2(T)| - sigma_2(|T|)`. Put
`H = sum_c sum_t Delta_2(S_{c,t})`. Summing the three identities gives

```text
sum_c delta_c = 3 E - H.
```

Therefore the sampled proposal is equivalent to `2 H <= 5 E + 1`. Individual
nonnegativity of the section defects and coordinate deficits does not prove this
upper bound on `H`.

An equivalent form uses
`T = sum_(all coordinate plane sections U) sigma_2(|U|)`. Each global
two-coordinate projection is counted in two section-projection families, so
`H = 2 E + 2 sigma_3(R) - T`. Thus the proposed bound is exactly

```text
2 T >= 4 sigma_3(R) - E - 1.
```

Exact checks reported on boxes up to `2 × 3 × 3` attain a largest value
`2H - 5E = 1`, at `R = 15`; the `2 × 2 × 2`, `2 × 2 × 3`, and `2 × 2 × 4` checks
have maximum zero. These checks remain finite evidence.

## Uniform-in-K constant-error statement is false

There are no constants `C, C'` independent of `K` such that
`E <= C * sum_c delta_c + C'` holds for every finite set. Take the star
`K_{1,2^d}` in dimension `K = 2^d`, with `R = 2^d + 1`. Each coordinate has
projection size `P_c = 2^d` and slice sizes `(2^d, 1)`. Substitution into the
profile definition gives `delta_c = 0` for every coordinate, whereas
`E = (d - 2) * 2^(d-1) + 1`, which is unbounded. This refutes the uniform-in-`K`
statement. It does not by itself refute a separate fixed-`K=3` statement.

## Unconditional Hölder replacement

For every finite nonempty `S ⊆ Z^K`, `K ≥ 3`, let `a_s^(c)` be the slice sizes,
`P_c = |pi_{-c}(S)|`, and

```text
E = sum_c P_c - sigma_K(R)
delta_c = P_c + sum_s sigma_{K-1}(a_s^(c)) - sigma_K(R).
```

Then

```text
sum_c delta_c >= E - (K - 1) * (sigma_K(R) - K * R^((K-1)/K)).
```

For `K = 3`, set `b_c(w_c) = a_(w_c)^(c)` and `S_c = sum_s sqrt(a_s^(c))`.
Four-term Hölder with weights `2/7, 2/7, 2/7, 1/7` gives

```text
R <= S_0^(2/7) S_1^(2/7) S_2^(2/7)
     * (sum_(w in S) b_0(w_0) b_1(w_1) b_2(w_2))^(1/7).
```

The last sum is at most `R^3`, since the slice sizes in each coordinate sum to
`R`. Hence `S_0 S_1 S_2 >= R^2`, and AM-GM yields
`S_0 + S_1 + S_2 >= 3 R^(2/3)`. Using `sigma_2(a) >= 2 sqrt(a)` in the exact
identity

```text
sum_c delta_c = E + sum_(c,s) sigma_2(a_s^(c)) - 2 sigma_3(R)
```

proves

```text
sum_c delta_c >= E - 2 * (sigma_3(R) - 3 R^(2/3)).
```

This replaces constant-error Lemma S in the `K = 3` averaging route. Its
profile-rounding error grows like `R^(1/3)`, so it is not a constant-error
bound. For general `K`, Hölder uses weights `alpha = (K-1)/(K^2-K+1)` on each
`b_c^(-1/(K-1))` factor and `beta = 1/(K^2-K+1)` on `product_c b_c`. With
`S_c = sum_s (a_s^(c))^((K-2)/(K-1))`, this gives `product_c S_c >= R^(K-1)`.
AM-GM and `sigma_(K-1)(a) >= (K-1) a^((K-2)/(K-1))` give the displayed
inequality.

## Remaining K=3 work

The Hölder estimate removes the need to prove the proposed constant-error
stability lemma for the K=3 averaging route. The complete telescoping closure
still needs its case-A boundary estimate, explicit constants in the split on
`E`, and the finite residual where all three coordinate deficits vanish. No
further work should be spent trying to prove the uniform-in-K constant-error
statement refuted above.
