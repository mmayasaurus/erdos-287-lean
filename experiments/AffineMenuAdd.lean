import AffineMenuMerge
open scoped BigOperators
namespace Erdos287

/-- Exact stride of the Minkowski sum of two nonempty integer menus.
This combines independent arithmetic blocks without listing pairs. -/
def affineMenuAdd (A B:Finset ℤ):Finset ℤ:=(A×ˢ B).image (fun x=>x.1+x.2)
theorem affine_menu_add_step (A B:Finset ℤ) (r s:ℤ) (hr:r∈A) (hs:s∈B):
    integerDifferenceStep (affineMenuAdd A B) (r+s)=
      Nat.gcd (integerDifferenceStep A r) (integerDifferenceStep B s):=by
  let g:=integerDifferenceStep (affineMenuAdd A B) (r+s)
  let h:=Nat.gcd (integerDifferenceStep A r) (integerDifferenceStep B s)
  change g=h
  apply Nat.dvd_antisymm
  · apply Nat.dvd_gcd
    · unfold integerDifferenceStep
      apply Finset.dvd_gcd
      intro x hx
      have hm:x+s∈affineMenuAdd A B:=Finset.mem_image.mpr ⟨(x,s),Finset.mem_product.mpr ⟨hx,hs⟩,rfl⟩
      have hd:=int_step_difference_dvd (affineMenuAdd A B) (r+s) (x+s) hm
      rw [show x+s-(r+s)=x-r by ring] at hd
      exact Int.natCast_dvd.mp hd
    · unfold integerDifferenceStep
      apply Finset.dvd_gcd
      intro x hx
      have hm:r+x∈affineMenuAdd A B:=Finset.mem_image.mpr ⟨(r,x),Finset.mem_product.mpr ⟨hr,hx⟩,rfl⟩
      have hd:=int_step_difference_dvd (affineMenuAdd A B) (r+s) (r+x) hm
      rw [show r+x-(r+s)=x-s by ring] at hd
      exact Int.natCast_dvd.mp hd
  · unfold g integerDifferenceStep
    apply Finset.dvd_gcd
    intro x hx
    obtain ⟨⟨a,b⟩,hab,rfl⟩:=Finset.mem_image.mp hx
    obtain ⟨ha,hb⟩:=Finset.mem_product.mp hab
    have hA:h∣(a-r).natAbs:=(Nat.gcd_dvd_left _ _).trans (Finset.gcd_dvd ha)
    have hB:h∣(b-s).natAbs:=(Nat.gcd_dvd_right _ _).trans (Finset.gcd_dvd hb)
    have hz:(h:ℤ)∣(a-r)+(b-s):=dvd_add (Int.natCast_dvd.mpr hA) (Int.natCast_dvd.mpr hB)
    rw [show a-r+(b-s)=a+b-(r+s) by ring] at hz
    exact Int.natCast_dvd.mp hz

#print axioms affine_menu_add_step
end Erdos287
