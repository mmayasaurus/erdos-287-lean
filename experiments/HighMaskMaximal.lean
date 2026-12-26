import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Max
open scoped BigOperators

namespace Erdos287

/-- Inclusion maximality of a selected feasible mask. The predicate can encode
    endpoint selection, gap geometry and every high-prime row. -/
theorem exists_card_max_mask {U : Finset ℕ} {P : Finset ℕ → Prop}
    (h : ∃ S ⊆ U, P S) :
    ∃ S ⊆ U, P S ∧ ∀ T ⊆ U, P T → T.card ≤ S.card := by
  classical
  let F := U.powerset.filter P
  have hF : F.Nonempty := by
    obtain ⟨S,hS,hP⟩ := h
    exact ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hS,hP⟩⟩
  obtain ⟨S,hS,hmax⟩ := Finset.exists_max_image F Finset.card hF
  obtain ⟨hSU,hP⟩ := Finset.mem_filter.mp hS
  exact ⟨S,Finset.mem_powerset.mp hSU,hP,fun T hT hPT =>
    hmax T (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hT,hPT⟩)⟩

/-- If geometry is monotone under restoring omissions, a cardinality-maximal
    passing mask has no nonempty omitted subset whose row contributions all vanish.
    This holds for an arbitrary family of additive groups of residue data. -/
theorem maximal_mask_no_zero_omission {R : Type*} {G : R → Type*} [∀ r, AddCommGroup (G r)]
    {U S : Finset ℕ} {geom : Finset ℕ → Prop}
    (w : (r : R) → ℕ → G r) (t : (r : R) → G r)
    (hS : S ⊆ U) (hg : geom S)
    (hmono : ∀ A B : Finset ℕ, A ⊆ B → B ⊆ U → geom A → geom B)
    (hrow : ∀ r, ∑ n ∈ S, w r n = t r)
    (hm : ∀ T ⊆ U, geom T → (∀ r, ∑ n ∈ T, w r n = t r) → T.card ≤ S.card)
    {H : Finset ℕ} (hH : H ⊆ U \ S) (hne : H.Nonempty) :
    ∃ r, (∑ n ∈ H, w r n) ≠ 0 := by
  classical
  by_contra! hz
  have hdis : Disjoint S H := Finset.disjoint_left.mpr (by
    intro n hn hnH
    exact (Finset.mem_sdiff.mp (hH hnH)).2 hn)
  have hHU : H ⊆ U := fun n hn => (Finset.mem_sdiff.mp (hH hn)).1
  have hT : S ∪ H ⊆ U := Finset.union_subset hS hHU
  have hgeom := hmono S (S ∪ H) Finset.subset_union_left hT hg
  have hrows : ∀ r, ∑ n ∈ S ∪ H, w r n = t r := by
    intro r
    rw [Finset.sum_union hdis, hrow r, hz r, add_zero]
  have hh := hm (S ∪ H) hT hgeom hrows
  rw [Finset.card_union_of_disjoint hdis] at hh
  have hp := Finset.card_pos.mpr hne
  omega

/-- When the row supports are disjoint, each individual omitted row is
    zero-sum-free in the corresponding group. -/
theorem maximal_mask_row_zero_free {R : Type*} {G : R → Type*} [DecidableEq R] [∀ r, AddCommGroup (G r)]
    {U S : Finset ℕ} {geom : Finset ℕ → Prop}
    (row : ℕ → R) (w : (r : R) → ℕ → G r) (t : (r : R) → G r)
    (hsupport : ∀ r n, row n ≠ r → w r n = 0)
    (hS : S ⊆ U) (hg : geom S)
    (hmono : ∀ A B : Finset ℕ, A ⊆ B → B ⊆ U → geom A → geom B)
    (hrow : ∀ r, ∑ n ∈ S, w r n = t r)
    (hm : ∀ T ⊆ U, geom T → (∀ r, ∑ n ∈ T, w r n = t r) → T.card ≤ S.card)
    {H : Finset ℕ} (hH : H ⊆ U \ S) (hne : H.Nonempty)
    (r : R) (hr : ∀ n ∈ H, row n = r) :
    (∑ n ∈ H, w r n) ≠ 0 := by
  intro hz
  obtain ⟨s,hs⟩ := maximal_mask_no_zero_omission w t hS hg hmono hrow hm hH hne
  by_cases h : s = r
  · subst s
    exact hs hz
  · apply hs
    apply Finset.sum_eq_zero
    intro n hn
    apply hsupport
    rw [hr n hn]
    exact Ne.symm h

#print axioms exists_card_max_mask
#print axioms maximal_mask_no_zero_omission
#print axioms maximal_mask_row_zero_free
end Erdos287
