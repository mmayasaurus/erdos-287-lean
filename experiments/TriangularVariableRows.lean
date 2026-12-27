import TriangularToggleSweep
open scoped BigOperators
namespace Erdos287

/-- A genuinely dependent family of residue groups, one per row.
This variant avoids requiring every row to hit every product-group
coordinate. Later pools are zero under earlier projections. -/
theorem triangular_dependent_selection (n:ℕ)
    (G:Fin n→Type*) [∀ i,AddCommGroup (G i)]
    (P:Fin n→Finset ℕ) (w:(i:Fin n)→ℕ→G i) (r:(i:Fin n)→G i)
    (hdis:∀ i j,i≠j→Disjoint (P i) (P j))
    (htri:∀ i j,i<j→∀ d∈P j,w i d=0)
    (hfull:∀ i,∀ t:G i,∃ S⊆P i,∑ d∈S,w i d=t):
    ∃ S⊆Finset.univ.biUnion P,∀ i,∑ d∈S,w i d=r i := by
  classical
  have step: ∀ k:ℕ,∃ S:Finset ℕ,
      S⊆(Finset.univ.filter fun i:Fin n=>i.val<k).biUnion P ∧
      ∀ i:Fin n,i.val<k→∑ d∈S,w i d=r i:=by
    intro k
    induction k with
    | zero=>exact ⟨∅,Finset.empty_subset _,by intros;omega⟩
    | succ k ih=>
      obtain ⟨S,hS,hpass⟩:=ih
      by_cases hk:k<n
      · let i:Fin n:=⟨k,hk⟩
        obtain ⟨T,hT,ht⟩:=hfull i (r i-∑ d∈S,w i d)
        have hd:Disjoint S T:=by
          apply Finset.disjoint_left.mpr
          intro d hd hd'
          obtain ⟨j,hj,hjd⟩:=Finset.mem_biUnion.mp (hS hd)
          have hj':j.val<k:=(Finset.mem_filter.mp hj).2
          have hji:j≠i:=by intro he;subst j;exact (Nat.lt_irrefl k) hj'
          exact (Finset.disjoint_left.mp (hdis j i hji) hjd (hT hd'))
        refine ⟨S∪T,?_,?_⟩
        · apply Finset.union_subset
          · apply hS.trans
            apply Finset.biUnion_subset_biUnion_of_subset_left
            intro j hj
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by have h:j.val<k:=(Finset.mem_filter.mp hj).2;omega⟩
          · intro d hd
            exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by dsimp [i];omega⟩,hT hd⟩
        · intro j hj
          rw [Finset.sum_union hd]
          by_cases hjk:j.val<k
          · have hz:∑ d∈T,w j d=0:=by
              apply Finset.sum_eq_zero
              intro d hd
              exact htri j i (by change j.val<k;exact hjk) d (hT hd)
            rw [hpass j hjk,hz,add_zero]
          · have hji:j=i:=Fin.ext (by dsimp [i];omega)
            subst j
            rw [ht];abel
      · refine ⟨S,?_,?_⟩
        · apply hS.trans
          apply Finset.biUnion_subset_biUnion_of_subset_left
          intro j hj
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by have h:j.val<k:=(Finset.mem_filter.mp hj).2;omega⟩
        · intro i hi
          exact hpass i (by have :=i.isLt;omega)
  obtain ⟨S,hS,hpass⟩:=step n
  refine ⟨S,hS.trans ?_,fun i=>hpass i i.isLt⟩
  apply Finset.biUnion_subset_biUnion_of_subset_left
  exact Finset.filter_subset _ _

theorem signed_weight_sum {G:Type*} [AddCommGroup G] (S A:Finset ℕ) (w:ℕ→G):
    (∑ d∈S,if d∈A then -w d else w d)=
      (∑ d∈S\A,w d)-(∑ d∈S∩A,w d) := by
  classical
  let z:=fun d=>if d∈A then -w d else w d
  have hsum:=Finset.sum_sdiff (f:=z) (Finset.inter_subset_left (s₁:=S) (s₂:=A))
  have he':S\(S∩A)=S\A:=by ext d;simp
  rw [he'] at hsum
  have h1:∑ d∈S\A,z d=∑ d∈S\A,w d:=Finset.sum_congr rfl (fun d hd=>by simp [z,(Finset.mem_sdiff.mp hd).2])
  have h2:∑ d∈S∩A,z d=-(∑ d∈S∩A,w d):=by
    rw [←Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun d hd=>by simp [z,(Finset.mem_inter.mp hd).2])
  rw [h1,h2,←sub_eq_add_neg] at hsum
  exact hsum.symm

theorem triangular_dependent_toggle (n:ℕ)
    (G:Fin n→Type*) [∀ i,AddCommGroup (G i)]
    (P:Fin n→Finset ℕ) (A:Finset ℕ)
    (w:(i:Fin n)→ℕ→G i) (r:(i:Fin n)→G i)
    (hdis:∀ i j,i≠j→Disjoint (P i) (P j))
    (htri:∀ i j,i<j→∀ d∈P j,w i d=0)
    (hfull:∀ i,∀ t:G i,∃ S⊆P i,∑ d∈S,w i d=t):
    ∃ T⊆Finset.univ.biUnion P,∀ i,(∑ d∈T\A,w i d)-(∑ d∈T∩A,w i d)=r i := by
  classical
  let z:=(fun i d=>if d∈A then -w i d else w i d)
  have hfull':∀ i,∀ t:G i,∃ S⊆P i,∑ d∈S,z i d=t:=by
    intro i t
    obtain ⟨S,hS,hs⟩:=signed_toggle_full_coverage (P i) (P i∩A) (w i) Finset.inter_subset_left (hfull i) t
    have he:S\(P i∩A)=S\A:=by
      ext d;have hh:d∈S→d∈P i:=fun hd=>hS hd
      simp;tauto
    have hf:S∩(P i∩A)=S∩A:=by
      ext d;have hh:d∈S→d∈P i:=fun hd=>hS hd
      simp;tauto
    rw [he,hf] at hs
    exact ⟨S,hS,(signed_weight_sum S A (w i)).trans hs⟩
  obtain ⟨T,hT,ht⟩:=triangular_dependent_selection n G P z r hdis
    (fun i j hij d hd=>by simp [z,htri i j hij d hd]) hfull'
  exact ⟨T,hT,fun i=>(signed_weight_sum T A (w i)).symm.trans (ht i)⟩
#print axioms triangular_dependent_selection
#print axioms triangular_dependent_toggle
end Erdos287
