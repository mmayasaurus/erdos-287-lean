import Mathlib.Tactic
open scoped BigOperators
namespace SieveGraphBarrier

/-- A guarantee of at least m successes alone cannot force a useful
pair when an independent m-element set exists. -/
theorem independent_count_obstruction {V : Type*} [DecidableEq V]
    (E : V→V→Prop) (S : Finset V) (m : ℕ)
    (hS : m≤S.card) (hI : ∀ x∈S,∀ y∈S,x≠y→¬ E x y) :
    ¬ (∀ T : Finset V,m≤T.card→∃ x∈T,∃ y∈T,x≠y∧E x y) := by
  intro h
  obtain ⟨x,hx,y,hy,hne,he⟩ := h S hS
  exact hI x hx y hy hne he

/-- A proper coloring with r colors yields an independent color
class of at least k/r vertices, in the equivalent product form. -/
theorem coloring_independent_bound {V : Type*} [DecidableEq V]
    (S : Finset V) (r : ℕ) (hr : 0<r) (color : V→Fin r)
    (E : V→V→Prop)
    (hproper : ∀ x∈S,∀ y∈S,x≠y→E x y→color x≠color y) :
    ∃ T⊆S, S.card≤r*T.card ∧ ∀ x∈T,∀ y∈T,x≠y→¬E x y := by
  classical
  let F := fun c : Fin r=>S.filter fun x=>color x=c
  have hd : ∀ a∈(Finset.univ : Finset (Fin r)),∀ b∈(Finset.univ : Finset (Fin r)),a≠b→Disjoint (F a) (F b) := by
    intro a ha b hb hab
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact hab ((Finset.mem_filter.mp hx).2.symm.trans (Finset.mem_filter.mp hy).2)
  have hu : Finset.univ.biUnion F=S := by
    ext x
    simp [F,Finset.mem_biUnion]
  have hs : (∑ c : Fin r,(F c).card)=S.card := by
    rw [←Finset.card_biUnion hd,hu]
  have hbig : ∃ c : Fin r,S.card≤r*(F c).card := by
    by_contra! hn
    have hlt : ∑ c : Fin r,r*(F c).card < ∑ _ : Fin r,S.card := by
      apply Finset.sum_lt_sum_of_nonempty
      · exact ⟨⟨0,hr⟩,Finset.mem_univ _⟩
      · intro c hc
        exact hn c
    rw [←Finset.mul_sum,hs] at hlt
    simp at hlt
  obtain ⟨c,hc⟩ := hbig
  refine ⟨F c,Finset.filter_subset _ _,hc,?_⟩
  intro x hx y hy hne he
  obtain ⟨hxS,hxc⟩ := Finset.mem_filter.mp hx
  obtain ⟨hyS,hyc⟩ := Finset.mem_filter.mp hy
  exact hproper x hxS y hyS hne he (hxc.trans hyc.symm)

#print axioms independent_count_obstruction
#print axioms coloring_independent_bound
end SieveGraphBarrier
