import XingTopShortRowGeneral
import XingForbiddenGeometry
open scoped BigOperators
namespace Erdos287

/-- At an exact power-of-two upper endpoint, an odd residual grid
is impossible: the pinned endpoint is the unique maximal dyadic carrier.
Truncation is essential, not just a convenience. -/
theorem xing_dyadic_endpoint_barrier (A:Finset ℕ) (a Y e:ℕ)
    (he:0<e) (hY0:0<Y) (hY:Y<2^e)
    (hA:∀ n∈A,0<n∧n≤2^e) (hg:gapSafe A a (2^e)):
    ¬Nat.lcmUpto (2^e)/xingOddLCM Y∣∑ n∈A,Nat.lcmUpto (2^e)/n := by
  classical
  intro hp
  have hQ0:0<(2:ℕ)^e:=by positivity
  have hnext:(2:ℕ)^e<2^(e+1):=by rw [pow_succ];omega
  have hcof:∀ j:ℕ,2^e*j∈A→j∣1:=by
    intro j hj
    obtain ⟨hl,hu⟩:=hA _ hj
    have hj0:0<j:=by
      by_contra! h
      have hj0:j=0:=by omega
      simpa [hj0] using hl
    have hj1:j≤1:=by
      by_contra! h
      have hh:=Nat.mul_le_mul_left (2^e) (show 2≤j by omega)
      omega
    have hj':j=1:=by omega
    simp [hj']
  have hsmall:(∑ j∈(Finset.Icc 1 ((2:ℕ)^e/2^e)).filter (fun j=>2^e*j∈A),1/j)<2:=by
    rw [Nat.div_self hQ0]
    have hsub:((Finset.Icc 1 1).filter (fun j=>2^e*j∈A))⊆({1}:Finset ℕ):=by
      intro j hj
      have hh:=Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1
      simp;omega
    have hh:=Finset.sum_le_sum_of_subset_of_nonneg (f:=fun j:ℕ=>1/j) hsub (fun _ _ _=>Nat.zero_le _)
    rw [show Finset.Icc (1:ℕ) 1 = {1} by ext x;simp] at hh ⊢
    simp only [Finset.sum_singleton,Nat.div_self (by decide : 0 < 1)] at hh
    omega
  have hD:(2:ℕ)^e*1∣Nat.lcmUpto (2^e):=by
    rw [mul_one]
    exact Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hQ0,le_rfl⟩)
  exact xing_top_short_row_general A Y (2^e) 2 e 1 hY0 hY.le (by decide) he hY le_rfl hnext
    (by decide) (by decide) hD hA hcof hsmall hp _ hg.2.1 dvd_rfl

#print axioms xing_dyadic_endpoint_barrier
end Erdos287
