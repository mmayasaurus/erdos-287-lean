import Mathlib.Tactic
open scoped BigOperators
namespace Erdos287
def pairVertices (E:Finset (ℕ×ℕ)):Finset ℕ:=E.biUnion (fun z=>{z.1,z.2})
/-- A maximal matching of separated pairs inside bounded blocks
leaves at most r sites per block. -/
theorem sparse_reserve_pair_packing (S:Finset ℕ) (M K r:ℕ)
    (hK:0<K) (hr:0<r) (hS:∀ d∈S,d≤M):
    ∃ E:Finset (ℕ×ℕ),
      (∀ z∈E,z.1∈S∧z.2∈S∧z.1+r≤z.2∧z.2-z.1<K) ∧
      (↑E:Set (ℕ×ℕ)).PairwiseDisjoint (fun z=>({z.1,z.2}:Finset ℕ)) ∧
      S.card≤2*E.card+r*(M/K+1) := by
  classical
  let G:Finset (ℕ×ℕ):=(S.product S).filter (fun z=>z.1+r≤z.2∧z.2-z.1<K)
  let good:=fun E:Finset (ℕ×ℕ)=>(↑E:Set (ℕ×ℕ)).PairwiseDisjoint (fun z=>({z.1,z.2}:Finset ℕ))
  let F:=G.powerset.filter good
  have hF:F.Nonempty:=by
    refine ⟨∅,Finset.mem_filter.mpr ⟨by simp,?_⟩⟩
    simp [good]
  obtain ⟨E,hEF,hmax⟩:=Finset.exists_max_image F Finset.card hF
  obtain ⟨hEG,hEd⟩:=Finset.mem_filter.mp hEF
  have hEG':E⊆G:=Finset.mem_powerset.mp hEG
  have hE:∀ z∈E,z.1∈S∧z.2∈S∧z.1+r≤z.2∧z.2-z.1<K:=by
    intro z hz
    obtain ⟨hmem,hl,hu⟩:=Finset.mem_filter.mp (hEG' hz)
    exact ⟨(Finset.mem_product.mp hmem).1,(Finset.mem_product.mp hmem).2,hl,hu⟩
  let V:=pairVertices E
  let T:=S\V
  have hno:∀ x∈T,∀ y∈T,x+r≤y→y-x<K→False:=by
    intro x hx y hy hxy hdist
    let z:ℕ×ℕ:=(x,y)
    have hzG:z∈G:=Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨(Finset.mem_sdiff.mp hx).1,(Finset.mem_sdiff.mp hy).1⟩,hxy,hdist⟩
    have hzE:z∉E:=by
      intro hz
      exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_biUnion.mpr ⟨z,hz,by simp [z]⟩)
    have hzD:∀ w∈E,Disjoint ({z.1,z.2}:Finset ℕ) {w.1,w.2}:=by
      intro w hw
      apply Finset.disjoint_left.mpr
      intro d hd hd'
      have hv:d∈V:=Finset.mem_biUnion.mpr ⟨w,hw,hd'⟩
      simp only [Finset.mem_insert,Finset.mem_singleton,z] at hd
      rcases hd with h|h
      · exact (Finset.mem_sdiff.mp hx).2 (h ▸ hv)
      · exact (Finset.mem_sdiff.mp hy).2 (h ▸ hv)
    have hnew:insert z E∈F:=by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_powerset.mpr (Finset.insert_subset_iff.mpr ⟨hzG,hEG'⟩),?_⟩
      intro u hu v hv hne
      rcases Finset.mem_insert.mp hu with rfl|hu'
      · exact hzD v ((Finset.mem_insert.mp hv).resolve_left (Ne.symm hne))
      · rcases Finset.mem_insert.mp hv with rfl|hv'
        · exact (hzD u hu').symm
        · exact hEd hu' hv' hne
    have hc:=hmax (insert z E) hnew
    rw [Finset.card_insert_of_notMem hzE] at hc
    omega
  have hT:∀ b∈T.image (fun d=>d/K), (T.filter (fun d=>d/K=b)).card≤r:=by
    intro b hb
    let U:=T.filter (fun d=>d/K=b)
    obtain ⟨x,hx,hxb⟩:=Finset.mem_image.mp hb
    have hne:U.Nonempty:=⟨x,Finset.mem_filter.mpr ⟨hx,hxb⟩⟩
    let m:=U.min' hne
    have hm:m∈U:=Finset.min'_mem _ _
    have hms:=Finset.mem_filter.mp hm
    have hsub:U⊆Finset.Ico m (m+r):=by
      intro y hy
      have hys:=Finset.mem_filter.mp hy
      have hmy:m≤y:=Finset.min'_le _ _ hy
      have hmlo:b*K≤m:=by rw [←hms.2];exact Nat.div_mul_le_self _ _
      have hyhi:y<(b+1)*K:=by
        apply (Nat.div_lt_iff_lt_mul hK).1
        rw [hys.2];omega
      have hdist:y-m<K:=by rw [Nat.add_mul,Nat.one_mul] at hyhi;omega
      have hshort: y<m+r:=by
        by_contra! hn
        exact hno m hms.1 y hys.1 hn hdist
      exact Finset.mem_Ico.mpr ⟨hmy,hshort⟩
    exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Ico];omega)
  have hTcard:T.card≤r*(M/K+1):=by
    rw [Finset.card_eq_sum_card_image (fun d=>d/K) T]
    have hh:=Finset.sum_le_sum hT
    rw [Finset.sum_const,nsmul_eq_mul] at hh
    refine hh.trans ?_
    have hb:T.image (fun d=>d/K)⊆Finset.range (M/K+1):=by
      intro b hb
      obtain ⟨d,hd,rfl⟩:=Finset.mem_image.mp hb
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (hS d (Finset.mem_sdiff.mp hd).1)))
    have hc:=Finset.card_le_card hb
    simp at hc
    nlinarith
  have hV:V.card≤2*E.card:=by
    have hh:V.card≤∑ z∈E,({z.1,z.2}:Finset ℕ).card:=Finset.card_biUnion_le
    refine hh.trans ?_
    have hb:∀ z∈E,({z.1,z.2}:Finset ℕ).card≤2:=fun z hz=>(Finset.card_insert_le _ _).trans (by simp)
    exact (Finset.sum_le_sum hb).trans (by simp [Nat.mul_comm])
  have hpart:S.card=T.card+(S∩V).card:=(Finset.card_sdiff_add_card_inter S V).symm
  have hIV:(S∩V).card≤V.card:=Finset.card_le_card Finset.inter_subset_right
  exact ⟨E,hE,hEd,by omega⟩
#print axioms sparse_reserve_pair_packing
end Erdos287
