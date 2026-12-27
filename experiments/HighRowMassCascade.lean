import IntrinsicMassGrid
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000

def highCascadeRows : Finset ℕ := {41,47,59}
def highCascadeCofactors (p:ℕ) : Finset ℕ := Finset.Icc ((224+p-1)/p) (900/p)
def highCascadeEven (p:ℕ) : Finset ℕ := (highCascadeCofactors p).filter (fun j=>j%2=0)
def highCascadeOdd (p:ℕ) : Finset ℕ := (highCascadeCofactors p).filter (fun j=>j%2=1)
def highCascadeGrid (p:ℕ) : ℕ := (highCascadeCofactors p).lcm id
def highCascadeMasks (p:ℕ) : Finset (Finset ℕ) :=
  (highCascadeOdd p).powerset.filter (fun A=>p∣∑ j∈(highCascadeEven p∪A),highCascadeGrid p/j)
def highCascadeMass (p:ℕ) (A:Finset ℕ) : ℚ := ∑ j∈(highCascadeEven p∪A),(1:ℚ)/(p*j:ℕ)
def highCascadeMenu (p:ℕ) : Finset ℚ := (highCascadeMasks p).image (highCascadeMass p)
def highCascadeRef (p:ℕ) : ℚ :=
  if p=41 then 6768533/232792560 else if p=47 then 6081359/232792560 else 4498098/232792560
def highCascadeTarget : ℚ := 17347990/232792560

theorem highCascade_41 : highCascadeMenu 41 =
    {5693589/232792560,5640549/232792560,5304629/232792560,6768533/232792560,6313749/232792560,6663813/232792560} := by decide +kernel
theorem highCascade_47 : highCascadeMenu 47 =
    {4173455/232792560,4290143/232792560,5765199/232792560,6284991/232792560,6081359/232792560} := by decide +kernel
theorem highCascade_59 : highCascadeMenu 59 =
    {4498098/232792560,5237122/232792560} := by decide +kernel

theorem highCascade_47_unique : affineMassPrune highCascadeRows highCascadeMenu highCascadeRef highCascadeTarget 47 =
    {6081359/232792560} := by decide +kernel
theorem highCascade_41_after :
    affineMassSweep highCascadeRows highCascadeRef highCascadeTarget highCascadeMenu [47,41] 41 =
    {6768533/232792560} := by decide +kernel
theorem highCascade_59_after :
    affineMassSweep highCascadeRows highCascadeRef highCascadeTarget highCascadeMenu [47,41,59] 59 =
    {4498098/232792560} := by decide +kernel

theorem highCascade_unique_masses (x:ℕ→ℚ)
    (hx:∀ p∈highCascadeRows,x p∈highCascadeMenu p)
    (hs:∑ p∈highCascadeRows,x p=highCascadeTarget) :
    x 41=6768533/232792560 ∧ x 47=6081359/232792560 ∧ x 59=4498098/232792560 := by
  have h47 := affine_mass_prune_safe highCascadeRows highCascadeMenu highCascadeRef x highCascadeTarget hx hs 47 (by decide)
  have h41 := affine_mass_sweep_safe highCascadeRows highCascadeMenu highCascadeRef x highCascadeTarget hx hs [47,41] 41 (by decide)
  have h59 := affine_mass_sweep_safe highCascadeRows highCascadeMenu highCascadeRef x highCascadeTarget hx hs [47,41,59] 59 (by decide)
  rw [highCascade_47_unique] at h47
  rw [highCascade_41_after] at h41
  rw [highCascade_59_after] at h59
  simpa using And.intro h41 (And.intro h47 h59)

#print axioms highCascade_41
#print axioms highCascade_47
#print axioms highCascade_59
#print axioms highCascade_unique_masses
end Erdos287
