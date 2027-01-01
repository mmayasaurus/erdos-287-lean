import XingModPropagation
open scoped BigOperators
namespace Erdos287
open Classical
noncomputable section

theorem xing_top_sum_dp_complete (w:ℕ→ℕ) (L:List ℕ) (x:ℕ)
    (hL:L.Nodup) (hx:x∈xingTopSumDP w L):
    ∃ T⊆L.toFinset,∑ j∈T,w j=x:=by
  induction L generalizing x with
  | nil=>
    have he:x=0:=Finset.mem_singleton.mp hx
    exact ⟨∅,Finset.empty_subset _,by simp [he]⟩
  | cons j L ih=>
    obtain ⟨hnot,hN⟩:=List.nodup_cons.mp hL
    have hsub:L.toFinset⊆(j::L).toFinset:=by simp
    rcases Finset.mem_union.mp hx with h|h
    · obtain ⟨T,hT,he⟩:=ih x hN h
      exact ⟨T,hT.trans hsub,he⟩
    · obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp h
      obtain ⟨T,hT,he⟩:=ih y hN hy
      have hj:j∉T:=fun hj=>hnot (List.mem_toFinset.mp (hT hj))
      exact ⟨insert j T,Finset.insert_subset_iff.mpr ⟨by simp,hT.trans hsub⟩,by rw [Finset.sum_insert hj,he]⟩

/-- Exact modular reachability subsumes the former interval rejection
whenever the pins form a subset of the allowed domain. -/
theorem xing_interval_reject_implies_mod (P U:Finset ℕ) (Y M J:ℕ)
    (hPU:P⊆U) (h:xingCanReject P U Y M J):
    xingModCanReject P U Y M J := by
  obtain ⟨p,e,K,hp,he,hy,hm,hK,hKJ,hj,hjp,hbad⟩:=h
  refine ⟨p,e,K,hp,he,hy,hm,hK,hKJ,hj,hjp,?_⟩
  dsimp
  let I:=Finset.Icc 1 (M/p^e)
  let F:=I.filter fun j=>p^e*j∈P
  let V:=I.filter fun j=>p^e*j∈U
  let D:=Nat.lcmUpto K
  let x:=∑ j∈F,D/j
  let L:=(V\F).sort (·≤·)
  intro hmem
  change (p-x%p)%p∈xingTopModDP p (fun j=>D/j) L at hmem
  rw [xing_top_mod_dp_image] at hmem
  obtain ⟨z,hz,heq⟩:=Finset.mem_image.mp hmem
  obtain ⟨T,hT,hsum⟩:=xing_top_sum_dp_complete (fun j=>D/j) L z (Finset.sort_nodup _ _) hz
  have hsub:T⊆V\F:=by rwa [Finset.sort_toFinset] at hT
  have hf:F⊆V:=fun j hj=>Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).1,hPU (Finset.mem_filter.mp hj).2⟩
  have hdis:Disjoint F T:=Finset.disjoint_left.mpr (fun j hj ht=>(Finset.mem_sdiff.mp (hsub ht)).2 hj)
  have huv: (F∪T)⊆V:=Finset.union_subset hf (hsub.trans Finset.sdiff_subset)
  have hhi: x+z≤∑ j∈V,D/j:=by
    have h:=Finset.sum_le_sum_of_subset (f:=fun j:ℕ=>D/j) huv
    rw [Finset.sum_union hdis,hsum] at h
    exact h
  have hp0:=hp.pos
  have hm1:x%p<p:=Nat.mod_lt _ hp0
  have hdiv:p∣x+z:=by
    apply Nat.dvd_iff_mod_eq_zero.mpr
    rw [Nat.add_mod,heq]
    by_cases hh:x%p=0
    · simp [hh]
    · have hb:p-x%p<p:=by omega
      rw [Nat.mod_eq_of_lt hb,show x%p+(p-x%p)=p by omega,Nat.mod_self]
  have hin:=forced_row_target_interval p x 0 z z hp0 (Nat.zero_le _) le_rfl hdiv
  simp only [Nat.add_zero] at hin
  have hfin:=hin.trans (Nat.div_le_div_right hhi)
  exact (not_le_of_gt hbad) hfin

#print axioms xing_top_sum_dp_complete
#print axioms xing_interval_reject_implies_mod
end
end Erdos287
