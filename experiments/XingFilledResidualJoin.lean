import XingCompatibleReserveFill
open Filter
open scoped Topology BigOperators
namespace Erdos287
open Classical
noncomputable local instance (p : Prop) : Decidable p := Classical.propDecidable p

/-- A compatible seed need not contain the reserve itself: filling
its odd smooth sites preserves the exact quotient. Only the neighboring
positions and the mass window need to be guaranteed. -/
theorem xing_filled_residual_join (k d:ℕ) (hk:64≤k):
    ∀ᶠ h:ℕ in atTop,∃ y≤h/16,∀ J:ℕ,0<J→J≤2^(d*(Nat.log 2 (h-y)+1))→17*J+1<2^(3*h-1)→
      ∀ B A:Finset ℕ,∀ a M:ℕ,
      2^y≤M → B.card≤2^(5*h/2-1) →
      let Q:=xingOddLCM (2^y)
      let S:=((Finset.Icc (2^(3*h-1)) (2^(3*h))).filter fun n=>0<n∧n∣Q∧∀ q j:ℕ,q.Prime→0<j→j≤J→n-1≠j*q∧n+1≠j*q)\(B∪xingProperContactBad (2^(3*h)) J)
      (∀ n∈A,0<n∧n≤M) → gapSafe A a M →
      (∀ n∈S,a<n∧n<M∧n-1∈A∧n+1∈A) →
      Nat.lcmUpto M/Q∣∑ n∈A,Nat.lcmUpto M/n →
      0<(∑ n∈A∪S,(1:ℚ)/n)-1 →
      (∑ n∈S,(1:ℚ)/n)/4≤(∑ n∈A∪S,(1:ℚ)/n)-1 →
      (∑ n∈A∪S,(1:ℚ)/n)-1≤3*(∑ n∈S,(1:ℚ)/n)/4 →
      ∃ T⊆A∪S,gapSafe ((A∪S)\T) a M ∧ ∑ n∈(A∪S)\T,(1:ℚ)/n=1 := by
  filter_upwards [xing_both_contact_residual_join k d hk] with h hh
  obtain ⟨y,hy,hs⟩:=hh
  refine ⟨y,hy,?_⟩
  intro J hJ hJb hJL B A a M hyM hB
  dsimp
  let Q:=xingOddLCM (2^y)
  let S:=((Finset.Icc (2^(3*h-1)) (2^(3*h))).filter fun n=>0<n∧n∣Q∧∀ q j:ℕ,q.Prime→0<j→j≤J→n-1≠j*q∧n+1≠j*q)\(B∪xingProperContactBad (2^(3*h)) J)
  intro hA hg hS hp hpos hlo hhi
  have hS':∀ n∈S,0<n∧n∣Q∧a<n∧n<M∧n-1∈A∧n+1∈A:=by
    intro n hn
    have hh:0<n∧n∣Q∧_ :=(Finset.mem_filter.mp (Finset.mem_sdiff.mp hn).1).2
    exact ⟨hh.1,hh.2.1,hS n hn⟩
  obtain ⟨hg',hc,hp'⟩:=xing_grid_fill_clear A S a M (2^y) hyM hg hS' hp
  have hAS:∀ n∈A∪S,0<n∧n≤M:=by
    intro n hn
    rcases Finset.mem_union.mp hn with h|h
    · exact hA n h
    · exact ⟨(hS' n h).1,(hS n h).2.1.le⟩
  obtain ⟨T,hT,hg'',hm,_⟩:=hs J hJ hJb hJL B (A∪S) a M hyM hB hAS hg' hc hp' hpos hlo hhi
  exact ⟨T,hT,hg'',hm⟩

#print axioms xing_filled_residual_join
end Erdos287
