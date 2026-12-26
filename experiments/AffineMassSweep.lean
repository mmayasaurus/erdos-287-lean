import AffineMenuGrids
open scoped BigOperators
namespace Erdos287
variable {ι:Type*} [DecidableEq ι]

def massDifferenceGrid (m:Finset ℚ) (r:ℚ) : ℕ := m.lcm (fun y=>(y-r).den)
def affineMassPrune (J:Finset ι) (menu:ι→Finset ℚ) (ref:ι→ℚ) (t:ℚ) (i:ι) : Finset ℚ :=
  (menu i).filter (fun x=>(t-(∑ j∈J,ref j)-(x-ref i)).den ∣
    (J.erase i).lcm (fun j=>massDifferenceGrid (menu j) (ref j)))

theorem affine_mass_prune_safe (J:Finset ι) (menu:ι→Finset ℚ) (ref x:ι→ℚ) (t:ℚ)
    (hx:∀ j∈J,x j∈menu j) (hs:∑ j∈J,x j=t) (i:ι) (hi:i∈J):
    x i∈affineMassPrune J menu ref t i :=
  Finset.mem_filter.mpr ⟨hx i hi,affine_menu_grid J menu ref x i t hi hx hs⟩

theorem affine_mass_prune_subset (J:Finset ι) (menu:ι→Finset ℚ) (ref:ι→ℚ) (t:ℚ) (i:ι) :
    affineMassPrune J menu ref t i⊆menu i :=
  Finset.filter_subset _ _

def affineMassStep (J:Finset ι) (ref:ι→ℚ) (t:ℚ) (menu:ι→Finset ℚ) (i:ι) : ι→Finset ℚ :=
  fun j=>if j=i then affineMassPrune J menu ref t i else menu j

def affineMassSweep (J:Finset ι) (ref:ι→ℚ) (t:ℚ) (menu:ι→Finset ℚ) (rows:List ι) : ι→Finset ℚ :=
  rows.foldl (affineMassStep J ref t) menu

theorem affine_mass_step_safe (J:Finset ι) (menu:ι→Finset ℚ) (ref x:ι→ℚ) (t:ℚ)
    (hx:∀ j∈J,x j∈menu j) (hs:∑ j∈J,x j=t) (i:ι) :
    ∀ j∈J,x j∈affineMassStep J ref t menu i j := by
  intro j hj
  by_cases he:j=i
  · subst j;simpa [affineMassStep] using affine_mass_prune_safe J menu ref x t hx hs i hj
  · simpa [affineMassStep,he] using hx j hj

theorem affine_mass_sweep_safe (J:Finset ι) (menu:ι→Finset ℚ) (ref x:ι→ℚ) (t:ℚ)
    (hx:∀ j∈J,x j∈menu j) (hs:∑ j∈J,x j=t) (rows:List ι) :
    ∀ j∈J,x j∈affineMassSweep J ref t menu rows j := by
  induction rows generalizing menu with
  | nil=>exact hx
  | cons i rows ih=>exact ih _ (affine_mass_step_safe J menu ref x t hx hs i)

theorem affine_mass_sweep_exclusion (J:Finset ι) (menu:ι→Finset ℚ) (ref x:ι→ℚ) (t:ℚ)
    (hx:∀ j∈J,x j∈menu j) (hs:∑ j∈J,x j=t) (rows:List ι) (i:ι) (hi:i∈J)
    (hbad:affineMassSweep J ref t menu rows i=∅) : False := by
  have h:=affine_mass_sweep_safe J menu ref x t hx hs rows i hi
  rw [hbad] at h
  exact Finset.notMem_empty _ h

#print axioms affine_mass_sweep_exclusion
end Erdos287
