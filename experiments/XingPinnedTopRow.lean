import XingLCMTopRowNumerator
import XingForcedNeighborCascade
import ForcedRowTargetInterval
open scoped BigOperators
namespace Erdos287

/-- Actual pinned and allowed denominator sets induce a closed
top-row integer interval. It must contain a multiple of the base
prime, even for proper prime powers. -/
theorem xing_pinned_top_row (A U P:Finset ℕ) (a Y M p e K:ℕ)
    (ha:0<a) (hY0:0<Y) (hY:Y≤M) (hp:p.Prime) (he:0<e) (hpY:Y<p^e) (hpM:p^e≤M)
    (hK:M/p^e≤K) (hk:p>K) (hKM:K≤M)
    (hA:∀ n∈A,a≤n∧n≤M) (hAU:A⊆U) (hPA:P⊆A)
    (hpass:Nat.lcmUpto M/xingOddLCM Y∣∑ n∈A,Nat.lcmUpto M/n):
    let L:=∑ j∈(Finset.Icc 1 (M/p^e)).filter (fun j=>p^e*j∈P),Nat.lcmUpto K/j
    let H:=∑ j∈(Finset.Icc 1 (M/p^e)).filter (fun j=>p^e*j∈U),Nat.lcmUpto K/j
    (L+p-1)/p≤H/p := by
  classical
  dsimp
  let I:=Finset.Icc 1 (M/p^e)
  let F:=I.filter (fun j=>p^e*j∈P)
  let V:=I.filter (fun j=>p^e*j∈U)
  let S:=I.filter (fun j=>p^e*j∈A)
  have hFS:F⊆S:=fun j hj=>Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).1,hPA (Finset.mem_filter.mp hj).2⟩
  have hSV:S⊆V:=fun j hj=>Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).1,hAU (Finset.mem_filter.mp hj).2⟩
  have hlo:=Finset.sum_le_sum_of_subset (f:=fun j:ℕ=>Nat.lcmUpto K/j) hFS
  have hhi:=Finset.sum_le_sum_of_subset (f:=fun j:ℕ=>Nat.lcmUpto K/j) hSV
  have hh:=xing_lcm_top_row_numerator A a Y M p e K ha hY0 hY hp he hpY hpM hK hk hKM hA hpass
  have H:=forced_row_target_interval p 0 _ _ _ hp.pos hlo hhi (by simpa using hh)
  simpa [F,V,I] using H

/-- All previously forced omissions generate pins, and every
subsequent maximal prime-power row must pass the interval test. -/
theorem xing_cascade_pinned_top_row (A U:Finset ℕ) (a Y M J t p e K:ℕ)
    (ha:0<a) (hY0:0<Y) (hY:Y≤M) (hJM:J≤M) (hp:p.Prime)
    (he:0<e) (hpY:Y<p^e) (hpM:p^e≤M) (hK:M/p^e≤K) (hk:p>K) (hKM:K≤M)
    (hA:A⊆Finset.Icc a M) (hAU:A⊆U) (hg:gapSafe A a M)
    (hpass:Nat.lcmUpto M/xingOddLCM Y∣∑ n∈A,Nat.lcmUpto M/n):
    let V:=(fun V=>xingCascadeStep V M Y J)^[t] U
    let P:=xingForcedNeighbors V a M
    let L:=∑ j∈(Finset.Icc 1 (M/p^e)).filter (fun j=>p^e*j∈P),Nat.lcmUpto K/j
    let H:=∑ j∈(Finset.Icc 1 (M/p^e)).filter (fun j=>p^e*j∈V),Nat.lcmUpto K/j
    (L+p-1)/p≤H/p := by
  dsimp
  obtain ⟨hPA,hAV⟩:=xing_cascade_geometry_sound A U a M Y J t ha hY0 hY hJM hA hAU hg hpass
  exact xing_pinned_top_row A _ _ a Y M p e K ha hY0 hY hp he hpY hpM hK hk hKM
    (fun n hn=>Finset.mem_Icc.mp (hA hn)) hAV hPA hpass

#print axioms xing_pinned_top_row
#print axioms xing_cascade_pinned_top_row
end Erdos287
