import IntrinsicMassGrid
open scoped BigOperators
namespace Erdos287
variable {ι:Type*} [DecidableEq ι]

theorem mass_grid_mono (m n:Finset ℚ) (r:ℚ) (h:n⊆m) :
    massDifferenceGrid n r∣massDifferenceGrid m r := by
  unfold massDifferenceGrid
  apply Finset.lcm_dvd
  intro x hx
  exact Finset.dvd_lcm (h hx)

theorem affine_mass_prune_mono (J:Finset ι) (m n:ι→Finset ℚ) (r:ι→ℚ) (t:ℚ) (i:ι)
    (h:∀ j∈J,n j⊆m j) (hi:i∈J) :
    affineMassPrune J n r t i⊆affineMassPrune J m r t i := by
  intro x hx
  have hh:=Finset.mem_filter.mp hx
  apply Finset.mem_filter.mpr
  refine ⟨h i hi hh.1, hh.2.trans ?_⟩
  apply Finset.lcm_dvd
  intro j hj
  exact (mass_grid_mono (m j) (n j) (r j) (h j (Finset.mem_of_mem_erase hj))).trans
    (Finset.dvd_lcm (f:=fun j=>massDifferenceGrid (m j) (r j)) hj)

/-- The filter remains monotone when the smaller menus are assigned
fresh references, provided both references are members of their menus. -/
theorem affine_mass_prune_rebase_mono (J:Finset ι) (m n:ι→Finset ℚ) (r s:ι→ℚ) (t:ℚ) (i:ι)
    (h:∀ j∈J,n j⊆m j) (hi:i∈J) (hr:∀ j∈J,r j∈m j) (hs:∀ j∈J,s j∈n j) :
    affineMassPrune J n s t i⊆affineMassPrune J m r t i := by
  rw [affine_mass_prune_ref_invariant J m r s t i hi hr (fun j hj=>h j hj (hs j hj))]
  exact affine_mass_prune_mono J m n s t i h hi

theorem affine_mass_step_mono (J:Finset ι) (m n:ι→Finset ℚ) (r:ι→ℚ) (t:ℚ) (i:ι)
    (h:∀ j∈J,n j⊆m j) :
    ∀ j∈J,affineMassStep J r t n i j⊆affineMassStep J r t m i j := by
  intro j hj
  by_cases he:j=i
  · subst j
    simpa [affineMassStep] using affine_mass_prune_mono J m n r t i h hj
  · simpa [affineMassStep,he] using h j hj

theorem affine_mass_sweep_mono (J:Finset ι) (m n:ι→Finset ℚ) (r:ι→ℚ) (t:ℚ) (rows:List ι)
    (h:∀ j∈J,n j⊆m j) :
    ∀ j∈J,affineMassSweep J r t n rows j⊆affineMassSweep J r t m rows j := by
  induction rows generalizing m n with
  | nil=>exact h
  | cons i rows ih=>exact ih _ _ (affine_mass_step_mono J m n r t i h)
#print axioms affine_mass_prune_rebase_mono
#print axioms affine_mass_sweep_mono
end Erdos287
