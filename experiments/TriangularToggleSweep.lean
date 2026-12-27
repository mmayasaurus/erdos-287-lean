import SignedToggleCoverage
open scoped BigOperators
namespace Erdos287
/-- Triangular row systems: each row has a disjoint pool, and
later pools leave earlier arithmetic residues untouched. A
targeted sweep succeeds from arbitrary initial occupancy. -/
theorem triangular_pool_selection {G:Type*} [AddCommGroup G]
    (n:ℕ) (P:Fin n→Finset ℕ) (w:Fin n→ℕ→G) (r:Fin n→G)
    (hdis:∀ i j,i≠j→Disjoint (P i) (P j))
    (htri:∀ i j,i<j→∀ d∈P j,w i d=0)
    (hfull:∀ i,∀ t:G,∃ S⊆P i,∑ d∈S,w i d=t):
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
          have hji:j≠i:=by intro he;subst j; exact (Nat.lt_irrefl k) hj'
          exact (Finset.disjoint_left.mp (hdis j i hji) hjd (hT hd'))
        refine ⟨S∪T,?_,?_⟩
        · apply Finset.union_subset
          · apply hS.trans
            apply Finset.biUnion_subset_biUnion_of_subset_left
            intro j hj
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by have h: j.val<k:=(Finset.mem_filter.mp hj).2;omega⟩
          · intro d hd
            apply Finset.mem_biUnion.mpr
            exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by dsimp [i];omega⟩,hT hd⟩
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

/-- Row-dependent groups are allowed by working in their product;
later rows have zero projection on every earlier constraint. -/
theorem triangular_signed_repair {G:Type*} [AddCommGroup G]
    (n:ℕ) (P:Fin n→Finset ℕ) (A:Finset ℕ)
    (w:Fin n→ℕ→G) (r:Fin n→G)
    (hdis:∀ i j,i≠j→Disjoint (P i) (P j))
    (htri:∀ i j,i<j→∀ d∈P j,w i d=0)
    (hfull:∀ i,∀ t:G,∃ S⊆P i,∑ d∈S,w i d=t):
    ∃ T⊆Finset.univ.biUnion P,
      ∀ i,(∑ d∈T\A,w i d)-(∑ d∈T∩A,w i d)=r i := by
  classical
  let z:=fun i:Fin n=>fun d:ℕ=>if d∈A then -w i d else w i d
  have hfull':∀ i:Fin n,∀ t:G,∃ S⊆P i,∑ d∈S,z i d=t:=by
    intro i t
    obtain ⟨S,hS,hs⟩:=signed_toggle_full_coverage (P i) (P i∩A) (w i) Finset.inter_subset_left (hfull i) t
    refine ⟨S,hS,?_⟩
    have he:S\(P i∩A)=S\A:=by
      ext d
      have hh:d∈S→d∈P i:=fun hd=>hS hd
      simp
      tauto
    have hf:S∩(P i∩A)=S∩A:=by
      ext d
      have hh: d∈S→d∈P i:=fun hd=>hS hd
      simp
      tauto
    rw [he,hf] at hs
    rw [←hs]
    have hsum:=Finset.sum_sdiff (f:=z i) (Finset.inter_subset_left (s₁:=S) (s₂:=A))
    have he':S\(S∩A)=S\A:=by ext d;simp
    rw [he'] at hsum
    have h1:∑ d∈S\A,z i d=∑ d∈S\A,w i d:=Finset.sum_congr rfl (fun d hd=>by simp [z,(Finset.mem_sdiff.mp hd).2])
    have h2:∑ d∈S∩A,z i d=-(∑ d∈S∩A,w i d):=by
      rw [←Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl (fun d hd=>by simp [z,(Finset.mem_inter.mp hd).2])
    rw [h1,h2,←sub_eq_add_neg] at hsum
    exact hsum.symm
  obtain ⟨T,hT,ht⟩:=triangular_pool_selection n P z r hdis
    (fun i j hij d hd=>by simp [z,htri i j hij d hd]) hfull'
  refine ⟨T,hT,fun i=>?_⟩
  rw [←ht i]
  have hsum:=Finset.sum_sdiff (f:=z i) (Finset.inter_subset_left (s₁:=T) (s₂:=A))
  have he':T\(T∩A)=T\A:=by ext d;simp
  rw [he'] at hsum
  have h1:∑ d∈T\A,z i d=∑ d∈T\A,w i d:=Finset.sum_congr rfl (fun d hd=>by simp [z,(Finset.mem_sdiff.mp hd).2])
  have h2:∑ d∈T∩A,z i d=-(∑ d∈T∩A,w i d):=by
    rw [←Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun d hd=>by simp [z,(Finset.mem_inter.mp hd).2])
  rw [h1,h2,←sub_eq_add_neg] at hsum
  exact hsum
#print axioms triangular_pool_selection
#print axioms triangular_signed_repair
end Erdos287
