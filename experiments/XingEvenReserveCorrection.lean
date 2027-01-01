import XingScaledGrid
import ReserveCorrection
open Filter
open scoped Topology BigOperators
namespace Erdos287

/-- Exact deletion at the even tag preserves the original odd neighbors,
which is the parity used by our earlier digit-repair construction. -/
theorem xing_even_reserve_correction (k:ℕ) (hk:64≤k):
    ∀ᶠ h:ℕ in atTop,∃ y≤h/16,∀ B A:Finset ℕ,∀ a b r:ℕ,∀ z:ℚ,
      B.card≤2^(5*h/2) →
      let Q:=xingOddLCM (2^y)
      let S:=((Finset.Icc (2^(3*h-1)) (2^(3*h))).filter fun n=>0<n∧n∣Q)\B
      let P:=S.image fun n=>2*n
      gapSafe A a b → (∀ n∈P,ClearSite A a b n) →
      0<r → (∑ n∈P,(1:ℚ)/n)/4≤(r:ℚ)/(2*Q) →
      (r:ℚ)/(2*Q)≤3*(∑ n∈P,(1:ℚ)/n)/4 →
      (∑ n∈A,(1:ℚ)/n)-z=(r:ℚ)/(2*Q) →
      ∃ V⊆A,gapSafe V a b∧∑ n∈V,(1:ℚ)/n=z := by
  filter_upwards [xing_scaled_middle_grid k hk] with h hh
  obtain ⟨y,hy,hs⟩:=hh
  refine ⟨y,hy,?_⟩
  intro B A a b r z hB
  dsimp
  intro hA hP hr hlo hhi ht
  obtain ⟨T,hT,he⟩:=hs B r 2 hB (by decide) hr hlo hhi
  have hgeo:∀ n∈T,ClearSite A a b n∧n%2=0:=by
    intro n hn
    obtain ⟨j,hj,hj'⟩:=Finset.mem_image.mp (hT hn)
    exact ⟨hP n (hT hn),by omega⟩
  have hsafe:=clear_parity_delete_safe A T a b 0 hA hgeo
  have hTA:T⊆A:=fun n hn=>(hgeo n hn).1.2.2.1
  have hsplit:=Finset.sum_sdiff (f:=fun n:ℕ=>(1:ℚ)/n) hTA
  exact ⟨A\T,Finset.sdiff_subset,hsafe,by linarith⟩

#print axioms xing_even_reserve_correction
end Erdos287
