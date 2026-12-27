import NormalizedGridCoprime
open scoped BigOperators
namespace Erdos287

/-- The normalized numerator menu divided by the raw cofactor LCM
is exactly the reciprocal mass menu at zero residue. -/
theorem normalized_cofactor_menu_equality (J:Finset ℕ) (p:ℕ) [Fact p.Prime]
    (hJ:∀ j∈J,0<j∧j<p) :
    (normalizedNumeratorMenu J (fun j=>((J.lcm id)/j:ℕ)) 0 p).image (fun x:ℤ=>(x:ℚ)/(J.lcm id:ℕ))
      =cofactorMenu J p 0 := by
  classical
  let C:=J.lcm id
  let w:=fun j:ℕ=>((C/j:ℕ):ℤ)
  have hp:0<p:=(Fact.out:Nat.Prime p).pos
  have hC:0<C:=by
    apply Nat.pos_of_ne_zero
    unfold C
    simp only [ne_eq,Finset.lcm_eq_zero_iff]
    push_neg
    exact fun j hj=>(hJ j hj).1.ne'
  have hpC:¬p∣C:=by
    intro hd
    obtain ⟨j,hj,hjd⟩:=prime_power_lcm_carrier J p 1 (Fact.out:Nat.Prime p) (by decide)
      (fun j hj=>(hJ j hj).1) (by simpa [C] using hd)
    have hdiv:p∣j:=by simpa using hjd
    exact not_le_of_gt (hJ j hj).2 (Nat.le_of_dvd (hJ j hj).1 hdiv)
  have hc0:(C:ZMod p)≠0:=fun h=>hpC ((ZMod.natCast_eq_zero_iff _ _).mp h)
  have hweight:∀ j∈J,((C/j:ℕ):ZMod p)=(C:ZMod p)*(j:ZMod p)⁻¹:=by
    intro j hj
    have hd:j∣C:=Finset.dvd_lcm hj
    apply (eq_mul_inv_iff_mul_eq₀ ?_).2
    · rw [←Nat.cast_mul,Nat.div_mul_cancel hd]
    · intro h
      have hv:=congrArg ZMod.val h
      rw [ZMod.val_natCast_of_lt (hJ j hj).2,ZMod.val_zero] at hv
      exact (hJ j hj).1.ne' hv
  have hiff (A:Finset ℕ) (hA:A⊆J) :
      (p:ℤ)∣(∑ j∈A,w j) ↔ ∑ j∈A,(j:ZMod p)⁻¹=0 := by
    rw [←ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp only [w,Int.cast_sum,Int.cast_natCast]
    rw [Finset.sum_congr rfl (fun j hj=>hweight j (hA hj)),←Finset.mul_sum,mul_eq_zero]
    simp [hc0]
  have hmass (A:Finset ℕ) (hA:A⊆J) (z:ℤ) (hz:∑ j∈A,w j=(p:ℤ)*z):
      (∑ j∈A,(1:ℚ)/(p*j:ℕ))=(z:ℚ)/C:=by
    rw [cofactor_cleared_mass J A p C hA hp hC (fun j hj=>⟨(hJ j hj).1,Finset.dvd_lcm hj⟩)]
    have hq:((∑ j∈A,C/j:ℕ):ℚ)=(p:ℚ)*(z:ℚ):=by
      have h:=congrArg (fun x:ℤ=>(x:ℚ)) hz
      simpa only [w,Int.cast_sum,Int.cast_natCast,Int.cast_mul,Nat.cast_sum] using h
    rw [hq];push_cast
    field_simp
  ext x
  constructor
  · intro hx
    obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hx
    obtain ⟨A,hA,rfl⟩:=Finset.mem_image.mp hz
    obtain ⟨hA,hd⟩:=Finset.mem_filter.mp hA
    have hA':A⊆J:=Finset.mem_powerset.mp hA
    have hd':(p:ℤ)∣∑ j∈A,w j:=by simpa [w,C] using hd
    obtain ⟨z,hz⟩:=hd'
    have hres:∑ j∈A,(j:ZMod p)⁻¹=0:=(hiff A hA').mp ⟨z,hz⟩
    apply Finset.mem_image.mpr
    refine ⟨A,Finset.mem_filter.mpr ⟨hA,hres⟩,?_⟩
    rw [hmass A hA' z hz]
    simp only [zero_add]
    change (z:ℚ)/C=((∑ j∈A,w j:ℤ)/(p:ℤ):ℤ)/ (C:ℚ)
    rw [hz,Int.mul_ediv_cancel_left _ (by exact_mod_cast hp.ne')]
  · intro hx
    obtain ⟨A,hA,rfl⟩:=Finset.mem_image.mp hx
    obtain ⟨hA,hs⟩:=Finset.mem_filter.mp hA
    have hA':A⊆J:=Finset.mem_powerset.mp hA
    obtain ⟨z,hz⟩:=(hiff A hA').mpr hs
    refine Finset.mem_image.mpr ⟨z,normalized_menu_mem J A w 0 p z (by exact_mod_cast hp.ne') hA' (by simpa using hz),?_⟩
    exact (hmass A hA' z hz).symm
#print axioms normalized_cofactor_menu_equality
end Erdos287
