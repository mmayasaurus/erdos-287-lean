import XingExecIteration
open scoped BigOperators
namespace Erdos287

/-- Exact DP applies to a whole prime-power modulus as well as to
one digit. Pinned and optional weights need not be positive units. -/
theorem xing_mod_power_subset_choice (m:ℕ) (w:ℕ→ℕ) (F V:Finset ℕ)
    (hm:0<m) (hFV:F⊆V):
    (m-(∑ j∈F,w j)%m)%m∈xingTopModDP m w ((V\F).sort (·≤·)) ↔
      ∃ S⊆V,F⊆S∧m∣∑ j∈S,w j := by
  classical
  let x:=∑ j∈F,w j
  let L:=(V\F).sort (·≤·)
  have hres (y:ℕ):m∣x+y↔y%m=(m-x%m)%m:=by
    constructor
    · intro hd
      have hh:=forced_row_residue_lower m x y hm hd
      have hmod:(x%m+y%m)%m=0:=by rw [←Nat.add_mod];exact Nat.dvd_iff_mod_eq_zero.mp hd
      have hxx:=Nat.mod_lt x hm
      have hyy:=Nat.mod_lt y hm
      obtain ⟨c,hc⟩:=Nat.dvd_iff_mod_eq_zero.mpr hmod
      by_cases hc0:c=0
      · rw [hc0,mul_zero] at hc
        have he:x%m=0:=by omega
        have hf:y%m=0:=by omega
        simp [he,hf]
      · have hc1:c=1:=by
          by_contra! h
          have hh:=Nat.mul_le_mul_left m (show 2≤c by omega)
          omega
        rw [hc1,mul_one] at hc
        have he:m-x%m=y%m:=by omega
        rw [he,Nat.mod_mod]
    · intro he
      apply Nat.dvd_iff_mod_eq_zero.mpr
      rw [Nat.add_mod,he]
      have hxx:=Nat.mod_lt x hm
      by_cases h:x%m=0
      · simp [h]
      · rw [Nat.mod_eq_of_lt (show m-x%m<m by omega),show x%m+(m-x%m)=m by omega,Nat.mod_self]
  constructor
  · intro h
    change (m-x%m)%m∈xingTopModDP m w L at h
    rw [xing_top_mod_dp_image] at h
    obtain ⟨z,hz,he⟩:=Finset.mem_image.mp h
    obtain ⟨T,hT,hs⟩:=xing_top_sum_dp_complete w L z (Finset.sort_nodup _ _) hz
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
    have hsplit:=Finset.sum_sdiff (f:=w) hFS
    have hxy:m∣x+(∑ j∈S\F,w j):=by rw [add_comm];rwa [hsplit]
    have hr:=xing_top_mod_dp_sound m w L (S\F) (Finset.sort_nodup _ _) hsub
    rw [(hres _).mp hxy] at hr
    exact hr

#print axioms xing_mod_power_subset_choice
end Erdos287
