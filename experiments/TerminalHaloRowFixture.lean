import TerminalRowNumerator
open scoped BigOperators
namespace Erdos287

/-- Two nonadjacent forced holes separately give individually
admissible anchors, but the joint medium-prime row rejects them. -/
theorem terminal_halo_row_fixture (S:Finset ℕ)
    (hS:S⊆Finset.Icc 3 29) (hg:(gridMass S).den∣1)
    (hgap:gapSafe S 3 29):False:=by
  have hb:∀ n∈S,0<n∧n≤29:=fun n hn=>by have h:=Finset.mem_Icc.mp (hS hn);omega
  have h13:13∉S:=fun hn=>actual_prime_pole_target S 29 13 2 1
    (by decide) (by decide) (by decide) (by decide +kernel) hb hg _ hn (by decide)
  have h22:22∉S:=fun hn=>actual_prime_pole_target S 29 11 2 1
    (by decide) (by decide) (by decide) (by decide +kernel) hb hg _ hn (by decide)
  have h14:14∈S:=(hgap.2.2 13 (by decide) (by decide)).resolve_left h13
  have h21:21∈S:=(hgap.2.2 21 (by decide) (by decide)).resolve_right h22
  let J:Finset ℕ:={1,2,3,4}
  have hJ:ordinaryRowCofactors S 7⊆J:=by
    intro j hj
    have h:=Finset.mem_Icc.mp (hS ((ordinary_row_image_mem S 7 j (by decide)).mp hj))
    simp [J]
    omega
  have hpass:=terminal_row_numerator S J 29 7 12 1 (by decide) (by decide) (by decide)
    hb hg (by decide) hJ (by decide +kernel)
  have h2:2∈ordinaryRowCofactors S 7:=(ordinary_row_image_mem S 7 2 (by decide)).mpr h14
  have h3:3∈ordinaryRowCofactors S 7:=(ordinary_row_image_mem S 7 3 (by decide)).mpr h21
  have hbad:∀ A∈J.powerset,2∈A→3∈A→¬7∣∑ j∈A,12/j:=by decide +kernel
  exact hbad _ (Finset.mem_powerset.mpr hJ) h2 h3 hpass

/-- Individually both induced anchors really are feasible in the
same middle row; the conflict is not a singleton omission test. -/
theorem terminal_halo_row_individual_control :
    (7∣∑ j∈({1,2,4}:Finset ℕ),12/j)∧(7∣∑ j∈({3,4}:Finset ℕ),12/j)∧
    (∀ A∈({1,2,3,4}:Finset ℕ).powerset,2∈A→3∈A→¬7∣∑ j∈A,12/j):=by decide +kernel
#print axioms terminal_halo_row_fixture
#print axioms terminal_halo_row_individual_control
end Erdos287
