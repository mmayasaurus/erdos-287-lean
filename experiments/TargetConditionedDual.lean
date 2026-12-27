import WeightedContactDual
open scoped BigOperators
namespace Erdos287

/-- A target-conditioned multiplier may be positive or negative.
An exact core subtotal permits shifting the cost without changing
the objective on its target fiber. -/
theorem target_conditioned_lower {ι:Type*} (J:Finset ι)
    (c m l:ι→ℚ) (lam t:ℚ)
    (hm:(∑ j∈J,m j)=t)
    (hl:∀ j∈J,l j≤c j+lam*m j):
    (∑ j∈J,l j)-lam*t≤∑ j∈J,c j:=by
  have h:=Finset.sum_le_sum hl
  rw [Finset.sum_add_distrib,←Finset.mul_sum,hm] at h
  linarith

/-- The strongest verified lower envelope may be selected separately
on each surviving grid point. The certificate family need not share
a multiplier. -/
theorem target_grid_dual_exclusion {ι:Type*} (J:Finset ι)
    (c m:ι→ℚ) (T:Finset ℚ) (E:ℚ)
    (hm:(∑ j∈J,m j)∈T)
    (hu:(∑ j∈J,c j)≤E)
    (hcert:∀ t∈T,∃ (lam:ℚ) (l:ι→ℚ),
      (∀ j∈J,l j≤c j+lam*m j) ∧ E<(∑ j∈J,l j)-lam*t):False:=by
  obtain ⟨lam,l,hl,hbad⟩:=hcert _ hm
  have hb:=target_conditioned_lower J c m l lam _ rfl hl
  linarith

/-- An affine certificate covers a whole target interval if it
excludes both endpoints; no grid-by-grid enumeration is needed. -/
theorem affine_target_interval (A lam E lo hi t:ℚ)
    (hl:lo≤t) (hh:t≤hi) (hlo:E<A-lam*lo) (hhi:E<A-lam*hi):
    E<A-lam*t:=by
  by_cases h:0≤lam
  · have hm:=mul_le_mul_of_nonneg_left hh h
    linarith
  · have hm:=mul_le_mul_of_nonpos_left hl (le_of_not_ge h)
    linarith

#print axioms target_conditioned_lower
#print axioms target_grid_dual_exclusion
#print axioms affine_target_interval
end Erdos287
