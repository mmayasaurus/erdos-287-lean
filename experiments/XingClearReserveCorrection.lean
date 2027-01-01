import XingGapProtectedReserve
import ReserveCorrection
open Filter
open scoped BigOperators
namespace Erdos287

/-- The exact smooth-grid theorem supplies the complete middle interval
of removable masses in a protected reserve. -/
theorem xing_clear_reserve_correction (k:ℕ) (hk:64≤k):
    ∀ᶠ h:ℕ in atTop,∃ y≤h/16,∀ B A:Finset ℕ,∀ a b r:ℕ,∀ z:ℚ,
      B.card≤2^(5*h/2) →
      let Q:=xingOddLCM (2^y)
      let S:=((Finset.Icc (2^(3*h-1)) (2^(3*h))).filter fun n=>0<n∧n∣Q)\B
      gapSafe A a b →
      (∀ n∈S,ClearSite A a b n) →
      0<r → (∑ n∈S,(1:ℚ)/n)/4≤(r:ℚ)/Q →
      (r:ℚ)/Q≤3*(∑ n∈S,(1:ℚ)/n)/4 →
      (∑ n∈A,(1:ℚ)/n)-z=(r:ℚ)/Q →
      ∃ V⊆A,gapSafe V a b∧∑ n∈V,(1:ℚ)/n=z := by
  filter_upwards [xing_middle_grid k hk] with h hh
  obtain ⟨y,hy,hs⟩:=hh
  refine ⟨y,hy,?_⟩
  intro B A a b r z hB
  dsimp
  let Q:=xingOddLCM (2^y)
  let S:=((Finset.Icc (2^(3*h-1)) (2^(3*h))).filter fun n=>0<n∧n∣Q)\B
  intro hA hS hr hlo hhi ht
  obtain ⟨T,hT,he⟩:=hs B r hB hr hlo hhi
  have hgeo:∀ n∈T,ClearSite A a b n∧n%2=1:=by
    intro n hn
    have hd: n∣Q:=(Finset.mem_filter.mp (Finset.mem_sdiff.mp (hT hn)).1).2.2
    obtain ⟨j,hj⟩:=Odd.of_dvd_nat (xing_odd_lcm_odd (2^y)) hd
    exact ⟨hS n (hT hn),by omega⟩
  have hsafe:=clear_parity_delete_safe A T a b 1 hA hgeo
  have hTA:T⊆A:=fun n hn=>(hgeo n hn).1.2.2.1
  have hsplit:=Finset.sum_sdiff (f:=fun n:ℕ=>(1:ℚ)/n) hTA
  exact ⟨A\T,Finset.sdiff_subset,hsafe,by linarith⟩

#print axioms xing_clear_reserve_correction
end Erdos287
