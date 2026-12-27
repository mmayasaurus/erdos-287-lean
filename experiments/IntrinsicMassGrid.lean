import AffineMassSweep
open scoped BigOperators
namespace Erdos287

/-- The difference grid of a nonempty menu is intrinsic: changing the
reference to any other member of the menu cannot change the grid. -/
theorem mass_grid_change_reference_dvd (m:Finset ℚ) (r s:ℚ) (hs:s∈m) :
    massDifferenceGrid m s ∣ massDifferenceGrid m r := by
  classical
  unfold massDifferenceGrid
  apply Finset.lcm_dvd
  intro x hx
  have ha:(x-r).den∣m.lcm (fun y=>(y-r).den):=Finset.dvd_lcm hx
  have hb:(s-r).den∣m.lcm (fun y=>(y-r).den):=Finset.dvd_lcm hs
  have h: x-s=(x-r)-(s-r):=by ring
  rw [h]
  exact (Rat.sub_den_dvd_lcm _ _).trans (Nat.lcm_dvd ha hb)

theorem mass_grid_reference_independent (m:Finset ℚ) (r s:ℚ) (hr:r∈m) (hs:s∈m) :
    massDifferenceGrid m r=massDifferenceGrid m s :=
  Nat.dvd_antisymm (mass_grid_change_reference_dvd m s r hr) (mass_grid_change_reference_dvd m r s hs)

/-- Restricting the menu and resetting the reference to an allowed
mass can only contract the intrinsic grid, by divisibility. -/
theorem mass_grid_restrict (m n:Finset ℚ) (r s:ℚ) (hn:n⊆m) (hs:s∈n) :
    massDifferenceGrid n s∣massDifferenceGrid m r := by
  classical
  apply (show massDifferenceGrid n s∣massDifferenceGrid m s from ?_).trans
    (mass_grid_change_reference_dvd m r s (hn hs))
  unfold massDifferenceGrid
  apply Finset.lcm_dvd
  intro x hx
  exact Finset.dvd_lcm (hn hx)

/-- The affine row filter is invariant under independent changes of
reference to other menu members. -/
theorem affine_mass_prune_ref_invariant {ι:Type*} [DecidableEq ι] (J:Finset ι)
    (menu:ι→Finset ℚ) (r s:ι→ℚ) (t:ℚ) (i:ι) (hi:i∈J)
    (hr:∀ j∈J,r j∈menu j) (hs:∀ j∈J,s j∈menu j) :
    affineMassPrune J menu r t i = affineMassPrune J menu s t i := by
  classical
  let D:ℕ := (J.erase i).lcm (fun j=>massDifferenceGrid (menu j) (r j))
  have hD : (J.erase i).lcm (fun j=>massDifferenceGrid (menu j) (s j))=D := by
    unfold D
    apply Finset.lcm_congr rfl
    intro j hj
    exact mass_grid_reference_independent _ _ _ (hs j (Finset.mem_of_mem_erase hj)) (hr j (Finset.mem_of_mem_erase hj))
  have hδ : (∑ j∈J.erase i,(s j-r j)).den∣D := by
    apply sum_den_dvd_common
    intro j hj
    exact (Finset.dvd_lcm (f:=fun y:ℚ=>(y-r j).den) (hs j (Finset.mem_of_mem_erase hj))).trans
      (Finset.dvd_lcm (f:=fun j=>massDifferenceGrid (menu j) (r j)) hj)
  have he (x:ℚ) : t-(∑ j∈J,s j)-(x-s i)=t-(∑ j∈J,r j)-(x-r i)-(∑ j∈J.erase i,(s j-r j)) := by
    rw [Finset.sum_sub_distrib]
    have h₁:=Finset.add_sum_erase J r hi
    have h₂:=Finset.add_sum_erase J s hi
    linarith
  ext x
  simp only [affineMassPrune,Finset.mem_filter,hD]
  change (x∈menu i ∧ (t-(∑ j∈J,r j)-(x-r i)).den∣D) ↔
    (x∈menu i ∧ (t-(∑ j∈J,s j)-(x-s i)).den∣D)
  rw [he]
  constructor
  · intro h
    exact ⟨h.1,(Rat.sub_den_dvd_lcm _ _).trans (Nat.lcm_dvd h.2 hδ)⟩
  · intro h
    refine ⟨h.1,?_⟩
    have hh:= (Rat.add_den_dvd_lcm (t-(∑ j∈J,r j)-(x-r i)-(∑ j∈J.erase i,(s j-r j)))
      (∑ j∈J.erase i,(s j-r j))).trans (Nat.lcm_dvd h.2 hδ)
    rwa [sub_add_cancel] at hh

#print axioms mass_grid_reference_independent
#print axioms mass_grid_restrict
#print axioms affine_mass_prune_ref_invariant
end Erdos287
