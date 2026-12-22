module

public import Mathlib.Data.List.OfFn
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Rat.BigOperators

@[expose] public section

open scoped BigOperators

namespace PalomarErdos287

theorem erdos287_window81
    (k : ℕ) (hk : 2 ≤ k) (s : Fin k → ℕ)
    (hmono : StrictMono s) (hfirst : 1 < s ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hk⟩)
    (hbound : ∀ i, s i ≤ 1358 * ((4 * 4756763419 ^ 115) / 500))
    (hsum : (∑ i, 1 / (s i : ℝ)) = 1) :
    3 ≤ @Finset.sup ℕ (Fin (k - 1))
      (Lattice.toSemilatticeSup (self := DistribLattice.toLattice (self := instDistribLatticeNat)))
      Nat.instOrderBot Finset.univ (fun i : Fin (k - 1) =>
      s ⟨i.val + 1, Nat.lt_sub_iff_add_lt.mp i.isLt⟩ -
      s ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le k 1)⟩) := by
  sorry

end PalomarErdos287
