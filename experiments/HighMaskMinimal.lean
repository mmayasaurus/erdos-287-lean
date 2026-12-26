import HighMaskMaximalActual
open scoped BigOperators
namespace Erdos287

/-- The dual extremal mask exists whenever the congruence and
    geometry requirements have a solution. -/
theorem exists_card_min_mask {U : Finset ℕ} {P : Finset ℕ → Prop}
    (h : ∃ S⊆U,P S) :
    ∃ S⊆U,P S ∧ ∀ T⊆U,P T → S.card≤T.card := by
  classical
  let F := U.powerset.filter P
  have hF : F.Nonempty := by
    obtain ⟨S,hS,hP⟩ := h
    exact ⟨S,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hS,hP⟩⟩
  obtain ⟨S,hS,hmin⟩ := Finset.exists_min_image F Finset.card hF
  obtain ⟨hSU,hP⟩ := Finset.mem_filter.mp hS
  exact ⟨S,Finset.mem_powerset.mp hSU,hP,fun T hT hPT =>
    hmin T (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hT,hPT⟩)⟩

/-- Every safely deletable nonempty subset of a cardinality-minimal
    passing mask has nonzero residue in at least one row. -/
theorem minimal_mask_no_zero_deletion {R : Type*} {G : R→Type*}
    [∀ r,AddCommGroup (G r)]
    {U S : Finset ℕ} {geom : Finset ℕ→Prop}
    (w : (r:R)→ℕ→G r) (t : (r:R)→G r)
    (hS:S⊆U) (hrow:∀ r,∑ n∈S,w r n=t r)
    (hm:∀ T⊆U,geom T→(∀ r,∑ n∈T,w r n=t r)→S.card≤T.card)
    {H : Finset ℕ} (hH:H⊆S) (hne:H.Nonempty) (hg:geom (S\H)) :
    ∃ r,(∑ n∈H,w r n)≠0 := by
  classical
  by_contra! hz
  have hTU : S\H⊆U := Finset.sdiff_subset.trans hS
  have hrows : ∀ r,∑ n∈S\H,w r n=t r := by
    intro r
    have he := Finset.sum_sdiff (f:=w r) hH
    rw [hz r,add_zero,hrow r] at he
    exact he
  have hc := hm (S\H) hTU hg hrows
  rw [Finset.card_sdiff_of_subset hH] at hc
  have hp := Finset.card_pos.mpr hne
  have hle := Finset.card_le_card hH
  omega

/-- An interior selected site is clear if both neighbors are selected.
    Clear sites themselves can be adjacent, so the safe deletion
    theorem insists on a common parity class. -/
def ClearSite (S : Finset ℕ) (a b n : ℕ) : Prop :=
    a<n ∧ n<b ∧ n∈S ∧ n-1∈S ∧ n+1∈S

instance (S : Finset ℕ) (a b n : ℕ) : Decidable (ClearSite S a b n) := by
  unfold ClearSite
  infer_instance

theorem clear_parity_delete_safe (S H : Finset ℕ) (a b r : ℕ)
    (hg:gapSafe S a b) (hH:∀ n∈H,ClearSite S a b n ∧ n%2=r) :
    gapSafe (S\H) a b := by
  classical
  refine ⟨Finset.mem_sdiff.mpr ⟨hg.1,?_⟩,Finset.mem_sdiff.mpr ⟨hg.2.1,?_⟩,?_⟩
  · intro h
    have hh := (hH a h).1.1
    omega
  · intro h
    have hh := (hH b h).1.2.1
    omega
  · intro i hi hb
    by_cases h:i∈H
    · have hh := hH i h
      have hnext : i+1∉H := by
        intro he
        have he' := (hH (i+1) he).2
        omega
      exact Or.inr (Finset.mem_sdiff.mpr ⟨hh.1.2.2.2.2,hnext⟩)
    · by_cases h':i+1∈H
      · have hh := (hH (i+1) h').1.2.2.2.1
        have hm : i+1-1=i := by omega
        rw [hm] at hh
        exact Or.inl (Finset.mem_sdiff.mpr ⟨hh,h⟩)
      · exact (hg.2.2 i hi hb).imp
          (fun hs=>Finset.mem_sdiff.mpr ⟨hs,h⟩) (fun hs=>Finset.mem_sdiff.mpr ⟨hs,h'⟩)

#print axioms exists_card_min_mask
#print axioms minimal_mask_no_zero_deletion
#print axioms clear_parity_delete_safe
end Erdos287
