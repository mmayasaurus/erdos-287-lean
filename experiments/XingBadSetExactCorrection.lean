import XingProtectedBadSet
open Filter
open scoped Topology BigOperators
namespace Erdos287

/-- If the starting mask has at most a power-sized neighborhood defect,
the reserve can be made clear by charging these defects to deletions.
The residual and mass conditions are still genuine assumptions. -/
theorem xing_bad_set_exact_correction (k:ℕ) (hk:64≤k):
    ∀ᶠ h:ℕ in atTop,∃ y≤h/16,∀ A:Finset ℕ,∀ a b r:ℕ,∀ z:ℚ,
      a≤2^(3*h-1) → 2^(3*h)≤b →
      2+3*(Finset.Icc a b\A).card≤2^(5*h/2) →
      let Q:=xingOddLCM (2^y)
      let B:=xingReserveBad (Finset.Icc a b) A a b
      let S:=((Finset.Icc (2^(3*h-1)) (2^(3*h))).filter fun n=>0<n∧n∣Q)\B
      gapSafe A a b →
      0<r → (∑ n∈S,(1:ℚ)/n)/4≤(r:ℚ)/Q →
      (r:ℚ)/Q≤3*(∑ n∈S,(1:ℚ)/n)/4 →
      (∑ n∈A,(1:ℚ)/n)-z=(r:ℚ)/Q →
      ∃ V⊆A,gapSafe V a b∧∑ n∈V,(1:ℚ)/n=z := by
  filter_upwards [xing_clear_reserve_correction k hk] with h hh
  obtain ⟨y,hy,hs⟩:=hh
  refine ⟨y,hy,?_⟩
  intro A a b r z ha hb hcount
  dsimp
  let Q:=xingOddLCM (2^y)
  let B:=xingReserveBad (Finset.Icc a b) A a b
  let S:=((Finset.Icc (2^(3*h-1)) (2^(3*h))).filter fun n=>0<n∧n∣Q)\B
  intro hA hr hlo hhi ht
  have hB:B.card≤2^(5*h/2):=(xing_reserve_bad_card (Finset.Icc a b) A a b).trans hcount
  have hclear:∀ n∈S,ClearSite A a b n:=by
    intro n hn
    obtain ⟨hm,_⟩:=Finset.mem_filter.mp (Finset.mem_sdiff.mp hn).1
    obtain ⟨hnL,hnM⟩:=Finset.mem_Icc.mp hm
    exact xing_reserve_bad_clear A a b n (Finset.mem_Icc.mpr ⟨ha.trans hnL,hnM.trans hb⟩) (Finset.mem_sdiff.mp hn).2
  exact hs B A a b r z hB hA hclear hr hlo hhi ht

#print axioms xing_bad_set_exact_correction
end Erdos287
