import OneUnitAbsorption
open scoped BigOperators
namespace Erdos287

/-- Any complete separated reserve whose sites are available in the
original selection can be omitted safely with the protected
neighbor hypothesis. A one-unit cofactor absorber then closes
the exact target. -/
theorem multiple_absorber_mass (A:Finset ℕ) (K:ℕ) (hK:0<K)
    (hA:gridMass A=1):
    gridMass (A.image (fun j=>K*j))=1/K:=by
  unfold gridMass at *
  rw [Finset.sum_image (fun i _ j _ h=>Nat.eq_of_mul_eq_mul_left hK h)]
  have hKq:(K:ℚ)≠0:=by exact_mod_cast hK.ne'
  have he: (∑ j∈A,(1:ℚ)/(K*j:ℕ))=(1/(K:ℚ))*(∑ j∈A,(1:ℚ)/j):=by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    push_cast
    rw [div_mul_eq_div_div]
    ring
  rw [he,hA,mul_one]

/-- An actual even-multiple absorption reserve is enough to
transfer a cofactor sum-one witness to a gap-valid sum-one list.
This is conditional on a complete protected reserve and exact
grid residual; no existence of either hypothesis is asserted. -/
theorem protected_even_multiple_absorption (a b K:ℕ) (F A:Finset ℕ)
    (hab:a≤b) (hK:0<K) (hF:F⊆Finset.Icc a b)
    (hend:a∉F∧b∉F) (hsep:separatedHoles F)
    (hreserve:A.image (fun j=>K*j)⊆safeEvenBaseline (Finset.Icc a b) F ∅ a b)
    (hA:gridMass A=1)
    (hgrid:(gridMass (Finset.Icc a b\F)-1).den∣K)
    (hpos:0<gridMass (Finset.Icc a b\F)-1)
    (hupper:gridMass (Finset.Icc a b\F)-1<2/K):
    ∃ S⊆Finset.Icc a b,gapSafe S a b ∧ gridMass S=1:=by
  let B:=A.image (fun j=>K*j)
  have htarget:=positive_one_grid_unit (gridMass (Finset.Icc a b\F)-1) K hK hgrid hpos hupper
  have hmass:gridMass B=gridMass (Finset.Icc a b\F)-1:=by rw [htarget];exact multiple_absorber_mass A K hK hA
  have h:=even_reserve_exact_target a b F B hab hF hend hsep hreserve hmass
  exact ⟨Finset.Icc a b\(F∪B),Finset.sdiff_subset,h⟩
#print axioms multiple_absorber_mass
#print axioms protected_even_multiple_absorption
end Erdos287
