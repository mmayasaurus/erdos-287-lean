import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
open scoped BigOperators
namespace Erdos287

/-- Adapt the prefix condition to an initially passing numerator.
A dummy leading row stores the initial invariant and has one
trivial digit. Later rows preserve it without needing a fresh
arbitrary-residue menu for the known high digits. -/
theorem initialized_nested_pair_selection (n:ℕ) (P:Fin n→Finset (ℕ×ℕ))
    (w:ℕ×ℕ→ℤ) (N:ℤ) (b q:Fin n→ℕ) (D:ℕ) (hD:0<D)
    (hinit:(D:ℤ)∣N)
    (hdis:∀ i j,i≠j→Disjoint (P i) (P j))
    (hb:∀ i,0<b i) (hq:∀ i,0<q i)
    (hpres:∀ i,∀ d∈P i,(D:ℤ)∣w d)
    (htri:∀ i j,i<j→∀ d∈P j,((b i*q i:ℕ):ℤ)∣w d)
    (hlayer:∀ i,∀ d∈P i,(b i:ℤ)∣w d)
    (hprior:∀ i:Fin n,∀ x:ℤ,(D:ℤ)∣x→
        (∀ j:Fin n,j < i →((b j*q j:ℕ):ℤ)∣x)→(b i:ℤ)∣x)
    (hfull:∀ i,∀ t:ZMod (q i),∃ S⊆P i,
      ∑ d∈S,(↑(w d/(b i:ℤ)):ZMod (q i))=t):
    ∃ S⊆Finset.univ.biUnion P,(D:ℤ)∣N+∑ d∈S,w d ∧
      ∀ i,((b i*q i:ℕ):ℤ)∣N+∑ d∈S,w d := by
  classical
  have step:∀ k:ℕ,∃ S:Finset (ℕ×ℕ),S⊆(Finset.univ.filter fun i:Fin n=>i.val<k).biUnion P ∧
      (D:ℤ)∣N+∑ d∈S,w d ∧ ∀ i:Fin n,i.val<k→((b i*q i:ℕ):ℤ)∣N+∑ d∈S,w d:=by
    intro k
    induction k with
    | zero=>exact ⟨∅,Finset.empty_subset _,by simpa using hinit,by intros;omega⟩
    | succ k ih=>
      obtain ⟨S,hS,hDpass,hpass⟩:=ih
      have hnext: (Finset.univ.filter fun i:Fin n=>i.val<k).biUnion P⊆
          (Finset.univ.filter fun i:Fin n=>i.val<k+1).biUnion P:=by
        apply Finset.biUnion_subset_biUnion_of_subset_left
        intro j hj
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by have h:j.val<k:=(Finset.mem_filter.mp hj).2;omega⟩
      by_cases hk:k<n
      · let i:Fin n:=⟨k,hk⟩
        let x:=N+∑ d∈S,w d
        obtain ⟨z,hz⟩:=hprior i x hDpass (fun j hj=>hpass j hj)
        obtain ⟨T,hT,ht⟩:=hfull i (- (z:ZMod (q i)))
        have hd:Disjoint S T:=by
          apply Finset.disjoint_left.mpr
          intro d hd hd'
          obtain ⟨j,hj,hjd⟩:=Finset.mem_biUnion.mp (hS hd)
          have hj':j.val<k:=(Finset.mem_filter.mp hj).2
          have hji:j≠i:=by intro he;subst j;exact (Nat.lt_irrefl k) hj'
          exact (Finset.disjoint_left.mp (hdis j i hji) hjd (hT hd'))
        refine ⟨S∪T,Finset.union_subset (hS.trans hnext) ?_,?_,?_⟩
        · intro d hd
          exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by dsimp [i];omega⟩,hT hd⟩
        · rw [Finset.sum_union hd,←add_assoc]
          exact dvd_add hDpass (Finset.dvd_sum fun d hd=>hpres i d (hT hd))
        · intro j hj
          rw [Finset.sum_union hd,←add_assoc]
          by_cases hjk:j.val<k
          · exact dvd_add (hpass j hjk) (Finset.dvd_sum fun d hd=>htri j i hjk d (hT hd))
          · have hji:j=i:=Fin.ext (by dsimp [i];omega)
            subst j
            change ((b i*q i:ℕ):ℤ)∣x+∑ d∈T,w d
            have hw:∑ d∈T,w d=(b i:ℤ)*∑ d∈T,w d/(b i:ℤ):=by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro d hd
              exact (Int.mul_ediv_cancel' (hlayer i d (hT hd))).symm
            rw [hw,hz,←mul_add,Nat.cast_mul]
            apply mul_dvd_mul_left
            have hcast:(↑(z+∑ d∈T,w d/(b i:ℤ)):ZMod (q i))=0:=by
              push_cast
              rw [ht]
              abel
            exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hcast
      · exact ⟨S,hS.trans hnext,hDpass,fun i hi=>hpass i (by have :=i.isLt;omega)⟩
  obtain ⟨S,hS,hDpass,hpass⟩:=step n
  refine ⟨S,hS.trans ?_,hDpass,fun i=>hpass i i.isLt⟩
  apply Finset.biUnion_subset_biUnion_of_subset_left
  exact Finset.filter_subset _ _
#print axioms initialized_nested_pair_selection
end Erdos287
