import CarrierPairCertificate
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def row7C (S:Finset ℕ):Finset ℕ:=maxPowerCofactors S 7 1

theorem row7C_subset (S:Finset ℕ) (hS:∀ n∈S,0<n∧n≤33):
    row7C S⊆({1,2,3,4}:Finset ℕ):=by
  intro j hj
  have h:=hS _ ((max_power_cofactor_carrier S 7 1 j (by decide)).mp hj)
  norm_num at h
  simp
  omega

theorem row7C_num (S:Finset ℕ) (hS:∀ n∈S,0<n∧n≤33)
    (hg:(gridMass S).den∣1):7∣∑ j∈row7C S,12/j:=by
  let J:=row7C S
  have hsub:=row7C_subset S hS
  have hJ:∀ j∈J,0<j∧j∣12:=by
    intro j hj
    have h:=hsub hj
    simp at h
    rcases h with rfl|rfl|rfl|rfl <;> decide
  have hrow:∀ n∈S,7^1∣n↔∃ j∈J,n=7^1*j:=by
    intro n hn
    constructor
    · rintro ⟨j,rfl⟩
      exact ⟨j,(max_power_cofactor_carrier S 7 1 j (by decide)).mpr hn,rfl⟩
    · rintro ⟨j,hj,rfl⟩
      exact dvd_mul_right _ _
  have hsub':J.image (fun j=>7^1*j)⊆S:=by
    intro n hn
    obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp hn
    exact (max_power_cofactor_carrier S 7 1 j (by decide)).mp hj
  have hg':(signedGridMass S (fun _=>true)).den∣1:=by
    simpa [signedGridMass,gridMass] using hg
  have h:=actual_signed_row_numerator S J (fun _=>true) 7 1 12 1
    (by decide) (by decide) (by decide) hJ hrow hsub' (fun n hn=>(hS n hn).1) (by decide) hg'
  simp [changeSign,←Nat.cast_sum] at h
  exact_mod_cast h

theorem row7_menu (J:Finset ℕ) (hJ:J⊆({1,2,3,4}:Finset ℕ))
    (hpass:7∣∑ j∈J,12/j): J=∅∨J={1,2,4}∨J={3,4}:=by
  have h : ∀ J∈({1,2,3,4}:Finset ℕ).powerset,
      7∣∑ j∈J,12/j → J=∅∨J={1,2,4}∨J={3,4} := by decide +kernel
  exact h J (Finset.mem_powerset.mpr hJ) hpass

theorem row7_menu_exact:
    (({1,2,3,4}:Finset ℕ).powerset.filter (fun J=>7∣∑ j∈J,12/j)) =
      {∅,{1,2,4},{3,4}} := by decide +kernel

-- A carrier absent from its row forces both neighboring sites.
private theorem row7_neighbor (S:Finset ℕ) (hg:gapSafe S 6 33) (n:ℕ)
    (hn:6<n∧n<33) (h:n∉S):n-1∈S ∧ n+1∈S := by
  constructor
  · have hz:=hg.2.2 (n-1) (by omega) (by omega)
    exact hz.resolve_right (by simpa [show n-1+1=n by omega] using h)
  · exact (hg.2.2 n (by omega) hn.2).resolve_left h

theorem row7_gap_mass_impossible (S:Finset ℕ) (hS:S⊆Finset.Icc 6 33)
    (hg:gapSafe S 6 33) (hm:gridMass S=1):False:=by
  have hpos:∀ n∈S,0<n∧n≤33:=by
    intro n hn
    have hh:=Finset.mem_Icc.mp (hS hn)
    omega
  have hgrid:(gridMass S).den∣1:=by rw [hm];decide
  have hmenu:=row7_menu (row7C S) (row7C_subset S hpos) (row7C_num S hpos hgrid)
  have hmem (j:ℕ):j∈row7C S ↔ 7*j∈S := by
    simpa [row7C] using max_power_cofactor_carrier S 7 1 j (by decide)
  have h6:=hg.1
  have h33:=hg.2.1
  rcases hmenu with h|h|h
  · have hn7:7∉S := by intro hz; have hh:=(hmem 1).mpr hz; rw [h] at hh; simp at hh
    have hn14:14∉S := by intro hz; have hh:=(hmem 2).mpr hz; rw [h] at hh; simp at hh
    have hn21:21∉S := by intro hz; have hh:=(hmem 3).mpr hz; rw [h] at hh; simp at hh
    have hn28:28∉S := by intro hz; have hh:=(hmem 4).mpr hz; rw [h] at hh; simp at hh
    obtain ⟨h6,h8⟩:=row7_neighbor S hg 7 (by decide) hn7
    obtain ⟨h13,h15⟩:=row7_neighbor S hg 14 (by decide) hn14
    obtain ⟨h20,h22⟩:=row7_neighbor S hg 21 (by decide) hn21
    obtain ⟨h27,h29⟩:=row7_neighbor S hg 28 (by decide) hn28
    have hF:({6,8,13,15,20,22,27,29,33}:Finset ℕ)⊆S:=by
      intro n hn; simp at hn; rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
    have hfloor:=disjoint_pair_singleton_floor S {9,11,16,18,23,25,30} {6,8,13,15,20,22,27,29,33} 6 33 (by decide) hg (by decide +kernel) hF (by decide +kernel) (by decide +kernel)
    rw [hm] at hfloor
    exact (by decide +kernel : ¬ (∑ n∈({9,11,16,18,23,25,30}:Finset ℕ),(1:ℚ)/(n+1:ℕ))+gridMass ({6,8,13,15,20,22,27,29,33}:Finset ℕ)≤1) hfloor
  · have h7: 7∈S := (hmem 1).mp (by rw [h]; decide)
    have h14: 14∈S := (hmem 2).mp (by rw [h]; decide)
    have h28: 28∈S := (hmem 4).mp (by rw [h]; decide)
    have hn21:21∉S := by intro hz; have hh:=(hmem 3).mpr hz; rw [h] at hh; simp at hh
    obtain ⟨h20,h22⟩:=row7_neighbor S hg 21 (by decide) hn21
    have hF:({6,7,14,20,22,28,33}:Finset ℕ)⊆S:=by
      intro n hn; simp at hn; rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
    have hfloor:=disjoint_pair_singleton_floor S {8,10,12,15,17,23,25,29,31} {6,7,14,20,22,28,33} 6 33 (by decide) hg (by decide +kernel) hF (by decide +kernel) (by decide +kernel)
    rw [hm] at hfloor
    exact (by decide +kernel : ¬ (∑ n∈({8,10,12,15,17,23,25,29,31}:Finset ℕ),(1:ℚ)/(n+1:ℕ))+gridMass ({6,7,14,20,22,28,33}:Finset ℕ)≤1) hfloor
  · have h21: 21∈S := (hmem 3).mp (by rw [h]; decide)
    have h28: 28∈S := (hmem 4).mp (by rw [h]; decide)
    have hn7:7∉S := by intro hz; have hh:=(hmem 1).mpr hz; rw [h] at hh; simp at hh
    have hn14:14∉S := by intro hz; have hh:=(hmem 2).mpr hz; rw [h] at hh; simp at hh
    obtain ⟨h6,h8⟩:=row7_neighbor S hg 7 (by decide) hn7
    obtain ⟨h13,h15⟩:=row7_neighbor S hg 14 (by decide) hn14
    have hF:({6,8,13,15,21,28,33}:Finset ℕ)⊆S:=by
      intro n hn; simp at hn; rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
    have hfloor:=disjoint_pair_singleton_floor S {9,11,16,18,22,24,26,29,31} {6,8,13,15,21,28,33} 6 33 (by decide) hg (by decide +kernel) hF (by decide +kernel) (by decide +kernel)
    rw [hm] at hfloor
    exact (by decide +kernel : ¬ (∑ n∈({9,11,16,18,22,24,26,29,31}:Finset ℕ),(1:ℚ)/(n+1:ℕ))+gridMass ({6,8,13,15,21,28,33}:Finset ℕ)≤1) hfloor
#print axioms row7_menu_exact
#print axioms row7_gap_mass_impossible
end Erdos287
