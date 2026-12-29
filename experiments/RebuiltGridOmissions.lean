import RebuiltGridExact
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem rb_omit_all : ∀ p∈rbBad,∀ d∈rbA,¬p∣d := by
  have hp : ∀ p∈rbBad,533<p ∧ p≤800 ∧ p∈rbH ∧ 2*p∈rbH := by decide +kernel
  intro p hpB d hd hdvd
  obtain ⟨k,hk⟩:=hdvd
  obtain ⟨hl,hu,h1,h2⟩:=hp p hpB
  have hdI:=Finset.mem_Icc.mp (rb_sub hd)
  have hk0:k≠0:=by intro h;subst k;simp at hk;omega
  have hkle:k≤2:=by
    by_contra! hh
    have h:=Nat.mul_le_mul (show 534≤p by omega) (show 3≤k by omega)
    omega
  have hk12:k=1∨k=2:=by omega
  rcases hk12 with rfl|rfl
  · have he:d=p:=by simpa using hk
    exact (Finset.mem_sdiff.mp hd).2 (Finset.mem_union_left _ (he.symm ▸ h1))
  · have he:d=2*p:=by simpa [mul_comm] using hk
    exact (Finset.mem_sdiff.mp hd).2 (Finset.mem_union_left _ (he.symm ▸ h2))
theorem rb_full_grid (t:ℕ) (ht:t≤10377) :
  ∃ S⊆rbA,compactGapSafe S 350 1600∧
    (∀ d∈S,boundedPrimePowers d 800)∧
    (∀ p∈rbBad,∀ d∈S,¬p∣d)∧
    (∑ d∈S,(1:ℚ)/d)=rbMass-t*(1/4324320:ℚ) := by
  obtain ⟨S,hS,hg,_,hs⟩:=rb_exact t ht
  exact ⟨S,hS,hg,fun d hd=>rb_smooth d (hS hd),fun p hp d hd=>rb_omit_all p hp d (hS hd),hs⟩
#print axioms rb_full_grid
end Erdos287
