import Arrangement.DefectRecursionBound

/-!
# The Lev–Rudnev projection-sum function `σ_n` (arithmetic definition)

Lev–Rudnev, *Minimising the sum of projections of a finite set*, Discrete Compute. Geom. 60 (2018),
recursion (9): with `(s+1)^i s^(n-i) ≤ m < (s+1)^(i+1) s^(n-i-1)` (`s ≥ 1`, `0 ≤ i < n`),
`σ_n(m) = σ_n(box) + σ_{n-1}(m - box)`.  We define it by structural recursion on `n`, with the chain
index found by `Nat.findGreatest` (no roots).  `cube K R = K*R - σ_K(R)` is the cube-order defect.
-/

namespace Arrangement

/-- The `t`-th closed-box size of the cube order in dimension `n`: `t = n*s + i ↦ (s+1)^i s^(n-i)`. -/
def chainSize (n t : ℕ) : ℕ := (t / n + 1) ^ (t % n) * (t / n) ^ (n - t % n)

/-- Sum of the `n` coordinate projections of the closed box `(s+1)^i s^(n-i)`. -/
def boxSigma (n s i : ℕ) : ℕ :=
  i * (s + 1) ^ (i - 1) * s ^ (n - i) + (n - i) * (s + 1) ^ i * s ^ (n - i - 1)

/-- Index of the largest closed box not exceeding `m`. -/
def chainIdx (n m : ℕ) : ℕ := Nat.findGreatest (fun t => chainSize n t ≤ m) (n * (m + 1))

/-- `σ_n(m)`: minimal sum of the `n` coordinate-hyperplane projections of an `m`-point set. -/
def sigma : ℕ → ℕ → ℕ
  | 0, _ => 0
  | 1, m => if m = 0 then 0 else 1
  | n + 2, m =>
    if m = 0 then 0 else
      boxSigma (n + 2) (chainIdx (n + 2) m / (n + 2)) (chainIdx (n + 2) m % (n + 2))
        + sigma (n + 1) (m - chainSize (n + 2) (chainIdx (n + 2) m))

/-- The cube-order defect `K R - σ_K(R)`. -/
def cube (K R : ℕ) : ℕ := K * R - sigma K R

#eval (List.range 17).map (fun R => cube 3 (R + 1))
#eval (List.range 30).all (fun R => cube 2 (R + 1) == Fk 2 (R + 1))
#eval (List.range 20).all (fun R => cube 3 (R + 1) == Fk 3 (R + 1))
-- verified once offline (3 min): `cube 4 R = Fk 4 R` for R ≤ 22; C++ tools cover K ≤ 5, R ≤ 120

end Arrangement
