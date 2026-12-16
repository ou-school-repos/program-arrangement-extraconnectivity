import Arrangement.LevRudnevLemma

/-!
# Slice sizes of the cube-order prefix along coordinate 1 (Lev–Rudnev, Step 1.3 / nested family)

`alpha d c m` is the size of the `c`-th slice (along the first coordinate) of the `m`-point initial
segment of the cube order in dimension `d`.  Defined arithmetically from the shell recursion.
-/

namespace Arrangement

/-- Slice size `α^{(d)}_c(m)`, `d ≥ 1` given as `d+1`. -/
def alpha : ℕ → ℕ → ℕ → ℕ
  | 0, c, m => if c < m then 1 else 0
  | d + 1, c, m =>
    if m = 0 then 0 else
      let n := d + 2
      let t := chainIdx n m
      let s := t / n
      let i := t % n
      let B := chainSize n t
      if i = 0 then
        (if c < s then s ^ (n - 1) else if c = s then m - B else 0)
      else
        (if c ≤ s then B / (s + 1) + alpha d c (m - B) else 0)

/-- `α` values for dimension `d+1` and size `m`, as a list over `c < m`. -/
def alphaList (d m : ℕ) : List ℕ := (List.range (m + 1)).map (fun c => alpha d c m)

#eval (List.range 40).all (fun m => (alphaList 2 m).sum == m)
#eval (List.range 60).all (fun m => (alphaList 3 m).sum == m)
#eval (List.range 60).all (fun m => (alphaList 3 m).Pairwise (· ≥ ·))
#eval (List.range 60).all (fun m => sigma 4 m == (if m = 0 then 0 else alpha 3 0 m + ((alphaList 3 m).map (sigma 3)).sum))
#eval (List.range 60).all (fun m => sigma 3 m == (if m = 0 then 0 else alpha 2 0 m + ((alphaList 2 m).map (sigma 2)).sum))
#eval (List.range 60).all (fun m => sigma 2 m == (if m = 0 then 0 else alpha 1 0 m + ((alphaList 1 m).map (sigma 1)).sum))
#eval (List.range 60).all (fun m => (List.range (m+1)).all fun c => alpha 3 c m ≤ alpha 3 c (m+1) ∧ alpha 3 c (m+1) ≤ alpha 3 c m + 1)

end Arrangement
