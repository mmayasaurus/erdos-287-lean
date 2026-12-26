import HighMaskMaximal
import HighRowAllScaleBridge
open scoped BigOperators
namespace Erdos287

/-- The maximality reduction applies directly to the original high-congruence
    feasibility test. Every nonempty omitted subset supported in a single
    row has nonzero residue in that row. -/
theorem high_mask_maximal_actual {R : Type*} [DecidableEq R]
    (rows : Finset R) (m : R → ℕ) (ridx : ℕ → R)
    (a b D : ℕ)
    (hsup : ∀ r ∈ rows, ∀ n ∈ Finset.Icc a b, ridx n ≠ r → m r ∣ D/n)
    (hex : ∃ S ⊆ Finset.Icc a b, gapSafe S a b ∧
      ∀ r ∈ rows, (∑ n∈S,D/n)%(m r)=D%(m r)) :
    ∃ S ⊆ Finset.Icc a b, gapSafe S a b ∧
      (∀ r ∈ rows, (∑ n∈S,D/n)%(m r)=D%(m r)) ∧
      ∀ r ∈ rows, ∀ H ⊆ Finset.Icc a b \ S, H.Nonempty →
        (∀ n∈H,ridx n=r) → (∑ n∈H,D/n)%(m r)≠0 := by
  classical
  let U := Finset.Icc a b
  let P := fun S : Finset ℕ => gapSafe S a b ∧ ∀ r ∈ rows, (∑ n∈S,D/n)%(m r)=D%(m r)
  obtain ⟨S,hS,hP,hm⟩ := exists_card_max_mask (U:=U) (P:=P) hex
  refine ⟨S,hS,hP.1,hP.2,?_⟩
  intro r hr H hH hne hrow hz
  let T := S ∪ H
  have hdis : Disjoint S H := Finset.disjoint_left.mpr (by
    intro n hn hnH
    exact (Finset.mem_sdiff.mp (hH hnH)).2 hn)
  have hU : H ⊆ U := fun n hn => (Finset.mem_sdiff.mp (hH hn)).1
  have hTU : T ⊆ U := Finset.union_subset hS hU
  have hg : gapSafe T a b := by
    refine ⟨Finset.mem_union_left _ hP.1.1, Finset.mem_union_left _ hP.1.2.1, ?_⟩
    intro i hi hj
    exact (hP.1.2.2 i hi hj).imp (Finset.mem_union_left _) (Finset.mem_union_left _)
  have hrows : ∀ s ∈ rows, (∑ n∈T,D/n)%(m s)=D%(m s) := by
    intro s hs
    have hzero : ((∑ n∈H,D/n:ℕ):ZMod (m s))=0 := by
      by_cases hsr : s=r
      · subst s
        apply (ZMod.natCast_eq_zero_iff _ _).2
        exact Nat.dvd_iff_mod_eq_zero.mpr hz
      · rw [Nat.cast_sum]
        apply Finset.sum_eq_zero
        intro n hn
        apply (ZMod.natCast_eq_zero_iff _ _).2
        apply hsup s hs n (hU hn)
        rw [hrow n hn]
        exact Ne.symm hsr
    have hsum : ((∑ n∈S,D/n:ℕ):ZMod (m s))=(D:ZMod (m s)) :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr (hP.2 s hs)
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    change ((∑ n∈S∪H,D/n:ℕ):ZMod (m s))=_
    rw [Finset.sum_union hdis,Nat.cast_add,hsum,hzero,add_zero]
  have hcard := hm T hTU ⟨hg,hrows⟩
  change (S∪H).card ≤ S.card at hcard
  rw [Finset.card_union_of_disjoint hdis] at hcard
  have hp := Finset.card_pos.mpr hne
  omega

#print axioms high_mask_maximal_actual
end Erdos287
