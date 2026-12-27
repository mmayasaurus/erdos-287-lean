import AffineMenuAdd
open scoped BigOperators
namespace Erdos287

/-- Exact union summary for every surviving allocation. Unlike
merging all count classes first, the references and local steps
are retained only for allocations whose mass bracket survives. -/
theorem affine_union_many_step {I:Type*} [DecidableEq I]
    (J : Finset I) (A : I→Finset ℤ) (r : I→ℤ) (r0:ℤ)
    (hr : ∀ i∈J,r i∈A i) :
    integerDifferenceStep (J.biUnion A) r0 =
      J.gcd (fun i=>Nat.gcd (integerDifferenceStep (A i) (r i)) (r i-r0).natAbs) := by
  classical
  let g:=integerDifferenceStep (J.biUnion A) r0
  let h:=J.gcd (fun i=>Nat.gcd (integerDifferenceStep (A i) (r i)) (r i-r0).natAbs)
  change g=h
  apply Nat.dvd_antisymm
  · unfold h
    apply Finset.dvd_gcd
    intro i hi
    apply Nat.dvd_gcd
    · exact int_step_restrict (J.biUnion A) (A i) r0 (r i)
        (fun x hx=>Finset.mem_biUnion.mpr ⟨i,hi,hx⟩) (hr i hi)
    · exact Int.natCast_dvd.mp (int_step_difference_dvd (J.biUnion A) r0 (r i)
        (Finset.mem_biUnion.mpr ⟨i,hi,hr i hi⟩))
  · unfold g integerDifferenceStep
    apply Finset.dvd_gcd
    intro x hx
    obtain ⟨i,hi,hxi⟩ := Finset.mem_biUnion.mp hx
    have hg : h∣Nat.gcd (integerDifferenceStep (A i) (r i)) (r i-r0).natAbs := Finset.gcd_dvd hi
    have ha := hg.trans (Nat.gcd_dvd_left _ _)
    have hb := hg.trans (Nat.gcd_dvd_right _ _)
    have hc : h∣(x-r i).natAbs := ha.trans (Finset.gcd_dvd hxi)
    have he : (h:ℤ)∣(x-r i)+(r i-r0) :=
      dvd_add (Int.natCast_dvd.mpr hc) (Int.natCast_dvd.mpr hb)
    rw [show x-r i+(r i-r0)=x-r0 by ring] at he
    exact Int.natCast_dvd.mp he

/-- Pruning menus by target bracketing preserves every possible
target occurrence. The exact gcd of the remaining union gives a
necessary arithmetic condition for an exact sum. -/
theorem target_pruned_union_dvd {I:Type*} [DecidableEq I]
    (J : Finset I) (A : I→Finset ℤ) (r L U : I→ℤ) (T r0 : ℤ)
    (hr : ∀ i∈J,r i∈A i)
    (hb : ∀ i∈J,∀ x∈A i,L i≤x∧x≤U i)
    (hT : T∈J.biUnion A) :
    (((J.filter (fun i=>L i≤T∧T≤U i)).gcd
      (fun i=>Nat.gcd (integerDifferenceStep (A i) (r i)) (r i-r0).natAbs):ℕ):ℤ)∣T-r0 := by
  let J' := J.filter (fun i=>L i≤T∧T≤U i)
  have hh : T∈J'.biUnion A := by
    obtain ⟨i,hi,ht⟩:=Finset.mem_biUnion.mp hT
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,hb i hi T ht⟩,ht⟩
  change ((J'.gcd _ : ℕ):ℤ)∣T-r0
  rw [←affine_union_many_step J' A r r0 (fun i hi=>hr i (Finset.mem_filter.mp hi).1)]
  exact int_step_difference_dvd _ _ _ hh

#print axioms affine_union_many_step
#print axioms target_pruned_union_dvd
end Erdos287
