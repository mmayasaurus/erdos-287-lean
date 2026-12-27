import IntrinsicIntegerLattice
open scoped BigOperators
namespace Erdos287

/-- A union of two nonempty affine menus has a gcd stride computable
from just its two old strides and the difference of their references.
The exact formula avoids enumerating the combined menu. -/
theorem affine_menu_union_step (A B:Finset ℤ) (r s:ℤ)
    (hr:r∈A) (hs:s∈B):
    integerDifferenceStep (A∪B) r =
      Nat.gcd (integerDifferenceStep A r)
        (Nat.gcd (integerDifferenceStep B s) (s-r).natAbs):=by
  let g:=integerDifferenceStep (A∪B) r
  let h:=Nat.gcd (integerDifferenceStep A r)
        (Nat.gcd (integerDifferenceStep B s) (s-r).natAbs)
  change g=h
  apply Nat.dvd_antisymm
  · apply Nat.dvd_gcd
    · exact int_step_restrict (A∪B) A r r Finset.subset_union_left hr
    · apply Nat.dvd_gcd
      · exact int_step_restrict (A∪B) B r s Finset.subset_union_right hs
      · exact Int.natCast_dvd.mp (int_step_difference_dvd _ r s (Finset.mem_union_right _ hs))
  · unfold g integerDifferenceStep
    apply Finset.dvd_gcd
    intro x hx
    rcases Finset.mem_union.mp hx with ha|hb
    · exact (Nat.gcd_dvd_left _ _).trans (Finset.gcd_dvd ha)
    · have hB:h∣integerDifferenceStep B s:=(Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _)
      have hS:h∣(s-r).natAbs:=(Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _)
      have hx:h∣(x-s).natAbs:=hB.trans (Finset.gcd_dvd hb)
      have hh:(h:ℤ)∣(x-s)+(s-r):=dvd_add (Int.natCast_dvd.mpr hx) (Int.natCast_dvd.mpr hS)
      rw [show x-s+(s-r)=x-r by ring] at hh
      exact Int.natCast_dvd.mp hh

/-- Translation changes the representative but not the stride. -/
theorem affine_menu_translate_step (A:Finset ℤ) (r t:ℤ):
    integerDifferenceStep (A.image (fun x=>x+t)) (r+t)=integerDifferenceStep A r:=by
  unfold integerDifferenceStep
  apply Nat.dvd_antisymm
  · apply Finset.dvd_gcd
    intro x hx
    have h:((A.image (fun x=>x+t)).gcd (fun x=>(x-(r+t)).natAbs)) ∣ ((x+t)-(r+t)).natAbs:=
      Finset.gcd_dvd (Finset.mem_image.mpr ⟨x,hx,rfl⟩)
    rwa [show x+t-(r+t)=x-r by ring] at h
  · apply Finset.dvd_gcd
    intro x hx
    obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp hx
    rw [show y+t-(r+t)=y-r by ring]
    exact Finset.gcd_dvd hy

/-- Union summaries and translated summaries are sound for arbitrary
finite integer menus regardless of the number of masked choices. -/
theorem affine_menu_union_summary (A B:Finset ℤ) (r s x:ℤ)
    (hr:r∈A) (hs:s∈B) (hx:x∈A∪B):
    (Nat.gcd (integerDifferenceStep A r)
        (Nat.gcd (integerDifferenceStep B s) (s-r).natAbs):ℤ)∣x-r:=by
  rw [←affine_menu_union_step A B r s hr hs]
  exact int_step_difference_dvd _ _ _ hx
#print axioms affine_menu_union_step
#print axioms affine_menu_translate_step
#print axioms affine_menu_union_summary
end Erdos287
