import HighMaskMinimal
import HighMaskZeroFreeBound
open scoped BigOperators
namespace Erdos287

/-- Minimal passing mask; any nonempty safely deletable single-row
    subset has nonzero residue. This is the exact dual to restoring
    omissions in a maximal passing mask. -/
theorem high_mask_minimal_actual {R : Type*} [DecidableEq R]
    (rows : Finset R) (m : R→ℕ) (ridx : ℕ→R) (a b D : ℕ)
    (hsup : ∀ r∈rows,∀ n∈Finset.Icc a b,ridx n≠r→m r∣D/n)
    (hex : ∃ S⊆Finset.Icc a b,gapSafe S a b ∧
      ∀ r∈rows,(∑ n∈S,D/n)%(m r)=D%(m r)) :
    ∃ S⊆Finset.Icc a b,gapSafe S a b ∧
      (∀ r∈rows,(∑ n∈S,D/n)%(m r)=D%(m r)) ∧
      ∀ r∈rows,∀ H⊆S,H.Nonempty→gapSafe (S\H) a b →
        (∀ n∈H,ridx n=r)→(∑ n∈H,D/n)%(m r)≠0 := by
  classical
  let U := Finset.Icc a b
  let P := fun S : Finset ℕ=>gapSafe S a b ∧ ∀ r∈rows,(∑ n∈S,D/n)%(m r)=D%(m r)
  obtain ⟨S,hS,hP,hm⟩ := exists_card_min_mask (U:=U) (P:=P) hex
  refine ⟨S,hS,hP.1,hP.2,?_⟩
  intro r hr H hH hne hg hrow hz
  have hrows : ∀ s∈rows,(∑ n∈S\H,D/n)%(m s)=D%(m s) := by
    intro s hs
    have hzero : ((∑ n∈H,D/n:ℕ):ZMod (m s))=0 := by
      by_cases heq:s=r
      · subst s
        exact (ZMod.natCast_eq_zero_iff _ _).2 (Nat.dvd_iff_mod_eq_zero.mpr hz)
      · rw [Nat.cast_sum]
        apply Finset.sum_eq_zero
        intro n hn
        apply (ZMod.natCast_eq_zero_iff _ _).2
        apply hsup s hs n (hS (hH hn))
        rw [hrow n hn]
        exact Ne.symm heq
    have htotal : ((∑ n∈S,D/n:ℕ):ZMod (m s))=(D:ZMod (m s)) :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr (hP.2 s hs)
    have hsplit := Finset.sum_sdiff (f:=fun n=>((D/n:ℕ):ZMod (m s))) hH
    rw [←Nat.cast_sum,←Nat.cast_sum,←Nat.cast_sum,hzero,add_zero,htotal] at hsplit
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mp hsplit
  have hc := hm (S\H) (Finset.sdiff_subset.trans hS) ⟨hg,hrows⟩
  rw [Finset.card_sdiff_of_subset hH] at hc
  have hp := Finset.card_pos.mpr hne
  have hle := Finset.card_le_card hH
  omega

#print axioms high_mask_minimal_actual
end Erdos287
