import Mathlib.Tactic
open scoped BigOperators
namespace Erdos287
/-- Exact grid coverage does imply target attainment if the desired
mass lies on that same grid and inside its attainable interval.
The discrete membership premise cannot be replaced by closeness. -/
theorem exact_grid_target (base target h:ℚ) (N:ℕ) (hh:0 < h)
    (hl:base-N*h ≤ target) (hu:target ≤ base)
    (hgrid:∃ k:ℤ,base-target=k*h) :
    ∃ t:ℕ,t ≤ N ∧ base-t*h=target := by
  obtain ⟨k,hk⟩:=hgrid
  have hnon:(0:ℚ) ≤ k:=by
    by_contra! h
    have hp:=mul_neg_of_neg_of_pos h hh
    linarith
  have hbound:(k:ℚ) ≤ N:=by
    by_contra! h
    have hp:=mul_lt_mul_of_pos_right h hh
    linarith
  have hkn:0 ≤ k:=by exact_mod_cast hnon
  have hkN:k ≤ (N:ℤ):=by exact_mod_cast hbound
  refine ⟨k.toNat,by omega,?_⟩
  have he:((k.toNat:ℕ):ℚ)=k:=by exact_mod_cast Int.toNat_of_nonneg hkn
  rw [he]
  linarith

#print axioms exact_grid_target
end Erdos287
