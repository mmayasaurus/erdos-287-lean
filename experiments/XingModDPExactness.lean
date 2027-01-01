import XingModUniqueCap
open scoped BigOperators
namespace Erdos287
open Classical
noncomputable section

/-- The pinned residue DP is exact as a test of the isolated row:
if it accepts, an actual cofactor selection exists between pins
and the allowed set. This is not yet global compatibility. -/
theorem xing_mod_row_choice_iff (p K:ℕ) (F V:Finset ℕ)
    (hp:0<p) (hFV:F⊆V):
    let D:=Nat.lcmUpto K
    (p-(∑ j∈F,D/j)%p)%p∈xingTopModDP p (fun j=>D/j) ((V\F).sort (·≤·)) ↔
      ∃ S⊆V,F⊆S∧p∣∑ j∈S,D/j := by
  dsimp
  let D:=Nat.lcmUpto K
  let x:=∑ j∈F,D/j
  let L:=(V\F).sort (·≤·)
  have hres (y:ℕ):p∣x+y↔y%p=(p-x%p)%p:=by
    constructor
    · intro hd
      have hm:(x%p+y%p)%p=0:=by rw [←Nat.add_mod];exact Nat.dvd_iff_mod_eq_zero.mp hd
      have hx:=Nat.mod_lt x hp
      have hy:=Nat.mod_lt y hp
      have hsum:x%p+y%p=0∨x%p+y%p=p:=by
        obtain ⟨c,hc⟩:=Nat.dvd_iff_mod_eq_zero.mpr hm
        by_cases hzero:c=0
        · left;simpa [hzero] using hc
        · right
          have hc1:c=1:=by
            by_contra! hc1
            have h2:=Nat.mul_le_mul_left p (show 2≤c by omega)
            omega
          simpa [hc1] using hc
      rcases hsum with h|h
      · have hx:x%p=0:=by omega
        have hy:y%p=0:=by omega
        simp [hx,hy]
      · have hh:p-x%p=y%p:=by omega
        rw [hh,Nat.mod_mod]
    · intro he
      apply Nat.dvd_iff_mod_eq_zero.mpr
      rw [Nat.add_mod,he]
      have hx:=Nat.mod_lt x hp
      by_cases hh:x%p=0
      · simp [hh]
      · rw [Nat.mod_eq_of_lt (show p-x%p<p by omega),show x%p+(p-x%p)=p by omega,Nat.mod_self]
  constructor
  · intro hm
    change (p-x%p)%p∈xingTopModDP p (fun j=>D/j) L at hm
    rw [xing_top_mod_dp_image] at hm
    obtain ⟨z,hz,he⟩:=Finset.mem_image.mp hm
    obtain ⟨T,hT,hs⟩:=xing_top_sum_dp_complete (fun j=>D/j) L z (Finset.sort_nodup _ _) hz
    have hsub:T⊆V\F:=by rwa [Finset.sort_toFinset] at hT
    have hdis:Disjoint F T:=Finset.disjoint_left.mpr (fun j hj ht=>(Finset.mem_sdiff.mp (hsub ht)).2 hj)
    refine ⟨F∪T,Finset.union_subset hFV (hsub.trans Finset.sdiff_subset),Finset.subset_union_left,?_⟩
    rw [Finset.sum_union hdis,hs]
    exact (hres z).mpr he
  · rintro ⟨S,hS,hFS,hd⟩
    have hsub:S\F⊆L.toFinset:=by
      dsimp [L]
      rw [Finset.sort_toFinset]
      exact fun j hj=>Finset.mem_sdiff.mpr ⟨hS (Finset.mem_sdiff.mp hj).1,(Finset.mem_sdiff.mp hj).2⟩
    have hsplit:=Finset.sum_sdiff (f:=fun j:ℕ=>D/j) hFS
    have hxy:p∣x+(∑ j∈S\F,D/j):=by rw [add_comm];rwa [hsplit]
    have hm:=xing_top_mod_dp_sound p (fun j=>D/j) L (S\F) (Finset.sort_nodup _ _) hsub
    rw [(hres _).mp hxy] at hm
    exact hm

#print axioms xing_mod_row_choice_iff
end
end Erdos287
