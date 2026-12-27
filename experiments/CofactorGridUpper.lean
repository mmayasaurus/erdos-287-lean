import LCMGridFullSaturation
import ActualHighPrimeNormalization
import CofactorGridTransfer
open scoped BigOperators
namespace Erdos287

theorem cofactor_zero_menu_upper (J:Finset ℕ) (p:ℕ) [Fact p.Prime]
    (hJ:∀ j∈J,0<j ∧ j<p) (A:Finset ℕ) (hA:A⊆J)
    (hs:∑ j∈A,(j:ZMod p)⁻¹=0) :
    (∑ j∈A,(1:ℚ)/(p*j:ℕ)).den∣J.lcm id := by
  let C:=J.lcm id
  have hp:0<p:=(Fact.out:Nat.Prime p).pos
  have hC:0<C:=by
    apply Nat.pos_of_ne_zero
    unfold C
    simp only [ne_eq,Finset.lcm_eq_zero_iff]
    push_neg
    exact fun j hj=>(hJ j hj).1.ne'
  have hweight:∀ j∈A,((C/j:ℕ):ZMod p)=(C:ZMod p)*(j:ZMod p)⁻¹:=by
    intro j hj
    have hd:j∣C:=Finset.dvd_lcm (hA hj)
    have hmul:((C/j:ℕ):ZMod p)*(j:ZMod p)=(C:ZMod p):=by rw [←Nat.cast_mul,Nat.div_mul_cancel hd]
    apply (eq_mul_inv_iff_mul_eq₀ ?_).2 hmul
    intro h
    have hv:=congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt (hJ j (hA hj)).2,ZMod.val_zero] at hv
    exact (hJ j (hA hj)).1.ne' hv
  have hzero:(p:ℤ)∣∑ j∈A,(C/j:ℕ):=by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    simp only [Int.cast_sum,Int.cast_natCast]
    rw [Finset.sum_congr rfl hweight,←Finset.mul_sum,hs,mul_zero]
  have hh:=signed_cofactor_grid A id (fun _=>1) p C hp hC
    (fun j hj=>⟨(hJ j (hA hj)).1,Finset.dvd_lcm (hA hj)⟩) (by simpa using hzero)
  simpa using hh

theorem cofactor_zero_grid_upper (J:Finset ℕ) (p:ℕ) [Fact p.Prime]
    (hJ:∀ j∈J,0<j∧j<p) :
    massDifferenceGrid (cofactorMenu J p 0) 0∣J.lcm id := by
  unfold massDifferenceGrid
  apply Finset.lcm_dvd
  intro x hx
  obtain ⟨A,hA,rfl⟩:=Finset.mem_image.mp hx
  obtain ⟨hA,hs⟩:=Finset.mem_filter.mp hA
  simpa using cofactor_zero_menu_upper J p hJ A (Finset.mem_powerset.mp hA) hs

#print axioms cofactor_zero_menu_upper
#print axioms cofactor_zero_grid_upper
end Erdos287
