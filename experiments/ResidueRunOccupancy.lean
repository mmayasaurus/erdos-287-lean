import ResidueRunLabels
open scoped BigOperators
namespace ConditionedHoles
/-- Ordered nondecreasing run labels are identical if their prefix
counts agree. The cumulative counts thus give a complete invariant
for the single-slide components. -/
theorem monotone_labels_from_prefix_counts (h : ℕ) (x y : Fin h→ℕ)
    (hx : Monotone x) (hy : Monotone y)
    (hc : ∀ t : ℕ, ((Finset.univ : Finset (Fin h)).filter (fun i=>x i≤t)).card=
      ((Finset.univ : Finset (Fin h)).filter (fun i=>y i≤t)).card) :
    x=y := by
  funext i
  by_contra hn
  rcases lt_or_gt_of_ne hn with hxy|hyx
  · let A := (Finset.univ : Finset (Fin h)).filter (fun j=>x j≤x i)
    let B := (Finset.univ : Finset (Fin h)).filter (fun j=>y j≤x i)
    have hsub : B⊆A := by
      intro j hj
      have hji : j ≤ i := by
        by_contra hn
        have hh := hy (le_of_not_ge hn)
        have hh' := (Finset.mem_filter.mp hj).2
        omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx hji⟩
    have hiA : i∈A := by simp [A]
    have hiB : i∉B := by simp [B,not_le_of_gt hxy]
    have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub,fun he=>hiB (he.symm ▸ hiA)⟩)
    exact (Nat.ne_of_lt hlt) (hc (x i)).symm
  · let A := (Finset.univ : Finset (Fin h)).filter (fun j=>x j≤y i)
    let B := (Finset.univ : Finset (Fin h)).filter (fun j=>y j≤y i)
    have hsub : A⊆B := by
      intro j hj
      have hji : j ≤ i := by
        by_contra hn
        have hh := hx (le_of_not_ge hn)
        have hh' := (Finset.mem_filter.mp hj).2
        omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hy hji⟩
    have hiB : i∈B := by simp [B]
    have hiA : i∉A := by simp [A,not_le_of_gt hyx]
    have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub,fun he=>hiA (he.symm ▸ hiB)⟩)
    exact (Nat.ne_of_lt hlt) (hc (y i))
#print axioms monotone_labels_from_prefix_counts

theorem residue_components_prefix_counts {G : Type*} [AddCommGroup G] [DecidableEq G]
    (v : ℕ→ℕ) (N h : ℕ) (hv : StrictMono v) (w : ℕ→G)
    (x y : Fin h→ℕ) (hx : feasible v N h x) (hy : feasible v N h y) :
    Relation.ReflTransGen (residueSlide v N w) x y ↔
      ∀ t : ℕ,((Finset.univ : Finset (Fin h)).filter (fun i=>runLabel w (x i)≤t)).card=
        ((Finset.univ : Finset (Fin h)).filter (fun i=>runLabel w (y i)≤t)).card := by
  rw [canonical_residue_components v N h hv w x y hx hy]
  constructor
  · intro he t
    simp only [he]
  · intro he i
    have hh := monotone_labels_from_prefix_counts h (fun i=>runLabel w (x i)) (fun i=>runLabel w (y i))
      ((runLabel_mono w).comp (feasible_mono v N h hv x hx).monotone)
      ((runLabel_mono w).comp (feasible_mono v N h hv y hy).monotone) he
    exact congrFun hh i
#print axioms residue_components_prefix_counts
end ConditionedHoles
