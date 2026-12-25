import SieveGraphBarrier
import Mathlib.Tactic
open scoped BigOperators
namespace BoundedDegreeColoring

/-- A finite graph with at most d neighbors per vertex
has a coloring by d+1 colors. -/
theorem greedy_coloring {V : Type*} [DecidableEq V]
    (S : Finset V) (E : V→V→Prop) [DecidableRel E]
    (d : ℕ) (hsym : ∀ x y,E x y→E y x)
    (hdeg : ∀ x∈S,(S.filter fun y=>E x y).card≤d) :
    ∃ c : V→Fin (d+1),∀ x∈S,∀ y∈S,x≠y→E x y→c x≠c y := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _=>0,by simp⟩
  | insert v S hv ih =>
    obtain ⟨c,hc⟩ := ih (fun x hx=>le_trans (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _))) (hdeg x (Finset.mem_insert_of_mem hx)))
    let blocked := (S.filter fun y=>E v y).image c
    have hb : blocked.card≤d := by
      apply le_trans Finset.card_image_le
      exact le_trans (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _))) (hdeg v (Finset.mem_insert_self _ _))
    have hfree : ∃ k : Fin (d+1),k∉blocked := by
      by_contra! hn
      have he : blocked=Finset.univ := Finset.eq_univ_of_forall hn
      rw [he,Finset.card_univ,Fintype.card_fin] at hb
      omega
    obtain ⟨k,hk⟩ := hfree
    let c' := fun x=>if x=v then k else c x
    refine ⟨c',?_⟩
    intro x hx y hy hne he
    rcases Finset.mem_insert.mp hx with rfl|hx <;> rcases Finset.mem_insert.mp hy with rfl|hy
    · exact (hne rfl).elim
    · have hyne : y≠x := Ne.symm hne
      simp [c',hyne]
      intro heq
      exact hk (Finset.mem_image.mpr ⟨y,Finset.mem_filter.mpr ⟨hy,he⟩,heq.symm⟩)
    · have hxne : x≠y := hne
      simp [c',hxne]
      intro heq
      exact hk (Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨(Finset.mem_insert.mp hx).resolve_left hne,hsym x y he⟩,heq⟩)
    · have hxne : x≠v := fun h=>hv (h ▸ hx)
      have hyne : y≠v := fun h=>hv (h ▸ hy)
      simp [c',hxne,hyne]
      exact hc x hx y hy hne he

theorem bounded_degree_independent {V : Type*} [DecidableEq V]
    (S : Finset V) (E : V→V→Prop) [DecidableRel E]
    (d : ℕ) (hsym : ∀ x y,E x y→E y x)
    (hdeg : ∀ x∈S,(S.filter fun y=>E x y).card≤d) :
    ∃ T⊆S,S.card≤(d+1)*T.card ∧ ∀ x∈T,∀ y∈T,x≠y→¬ E x y := by
  obtain ⟨c,hc⟩:=greedy_coloring S E d hsym hdeg
  exact SieveGraphBarrier.coloring_independent_bound S (d+1) (by omega) c E hc
#print axioms greedy_coloring
#print axioms bounded_degree_independent
end BoundedDegreeColoring
