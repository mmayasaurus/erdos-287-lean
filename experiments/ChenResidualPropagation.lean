import ChenResidualUniqueCarrier
open scoped BigOperators
namespace Erdos287
open Classical
noncomputable section
/-- A round of exact forced/forbidden deductions on an arbitrary
residual target. The arithmetic tests require no row enumeration:
including or excluding a site can be rejected by its residual grid. -/
def residualGridAllowed (V D:Finset ℕ) (z:ℚ):Prop :=
  (z-∑ n∈D,(1:ℚ)/n).den∣(V\D).lcm id

def residualGridPropagate (V D:Finset ℕ) (z:ℚ):Finset ℕ×Finset ℕ :=
  let V' := V.filter (fun n=>residualGridAllowed V (insert n D) z)
  let D' := D ∪ (V.filter (fun n=>¬residualGridAllowed (V.erase n) D z))
  (V',D')

theorem residualGridAllowed_sound (V D S:Finset ℕ) (z:ℚ)
    (hV:∀ n∈V,0<n) (hS:S⊆V) (hD:D⊆S)
    (hs:∑ n∈S,(1:ℚ)/n=z):residualGridAllowed V D z :=
  forced_residual_den_dvd V D S z hV hD hS hs

theorem residual_grid_propagate_sound (V D S:Finset ℕ) (z:ℚ)
    (hV:∀ n∈V,0<n) (hS:S⊆V) (hD:D⊆S)
    (hs:∑ n∈S,(1:ℚ)/n=z):
    let out:=residualGridPropagate V D z
    S⊆out.1∧out.2⊆S := by
  dsimp [residualGridPropagate]
  constructor
  · intro n hn
    exact Finset.mem_filter.mpr ⟨hS hn,residualGridAllowed_sound V (insert n D) S z hV hS
      (Finset.insert_subset_iff.mpr ⟨hn,hD⟩) hs⟩
  · apply Finset.union_subset hD
    intro n hn
    obtain ⟨hv,hbad⟩:=Finset.mem_filter.mp hn
    by_contra hnS
    have hSV:S⊆V.erase n:=fun m hm=>Finset.mem_erase.mpr ⟨fun he=>hnS (he ▸ hm),hS hm⟩
    exact hbad (residualGridAllowed_sound (V.erase n) D S z (fun m hm=>hV m (Finset.mem_of_mem_erase hm)) hSV hD hs)

#print axioms residual_grid_propagate_sound
end
end Erdos287
