import CompactReflectionPairRigidity
import CompactDemandCubeCauchy
import DivisorPowerBudget
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem inverse_difference_rigidity (p K i j e:ℕ) [Fact p.Prime]
    (hi:0 < i) (hj:0 < j) (he:0 < e)
    (hib:i≤K) (hjb:j≤K) (heb:e≤K) (hp:2*K^2 < p)
    (h:(i:ZMod p)⁻¹-(j:ZMod p)⁻¹=(e:ZMod p)⁻¹):
    e*j=e*i+i*j := by
  have hKp:K < p:=by nlinarith [Nat.le_mul_self K]
  have unit (x:ℕ) (hx:0 < x) (hxb:x≤K):(x:ZMod p)≠0:=by
    intro hh
    have hd:p∣x:=(ZMod.natCast_eq_zero_iff x p).mp hh
    have :=Nat.le_of_dvd hx hd
    omega
  have h1:((e*j:ℕ):ZMod p)=((e*i+i*j:ℕ):ZMod p):=by
    push_cast
    field_simp [unit i hi hib,unit j hj hjb,unit e he heb] at h
    linear_combination h
  have H1:e*j≤2*K^2:=by
    have := Nat.mul_le_mul heb hjb
    nlinarith
  have H2:e*i+i*j≤2*K^2:=by
    have :=Nat.mul_le_mul heb hib
    have :=Nat.mul_le_mul hib hjb
    nlinarith
  have hh:=congrArg ZMod.val h1
  rw [ZMod.val_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt (H1.trans_lt hp),Nat.mod_eq_of_lt (H2.trans_lt hp)] at hh
  exact hh

theorem reciprocal_difference_factor (i j e:ℕ)
    (hi:0 < i) (hj:0 < j) (he:0 < e) (h:e*j=e*i+i*j):
    i < e ∧ (e-i)*(j+e)=e^2 := by
  have hlt:i < e:=by
    by_contra! hn
    have :=Nat.mul_le_mul_right j hn
    nlinarith [Nat.mul_pos he hi]
  refine ⟨hlt,?_⟩
  zify [hlt.le] at h ⊢
  nlinarith

theorem reciprocal_difference_divisor_bound (A:Finset ℕ) (e:ℕ) (he:0 < e)
    (h:∀ i∈A,∃ j:ℕ,0 < i ∧ 0 < j ∧ e*j=e*i+i*j):
    A.card≤(e^2).divisors.card := by
  classical
  let f:ℕ→ℕ:=fun i=>e-i
  have hsub:A.image f⊆(e^2).divisors:=by
    intro d hd
    obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hd
    obtain ⟨j,hi0,hj0,hh⟩:=h i hi
    obtain ⟨_,hh⟩:=reciprocal_difference_factor i j e hi0 hj0 he hh
    exact Nat.mem_divisors.mpr ⟨⟨j+e,hh.symm⟩,by positivity⟩
  have hinj:Set.InjOn f A:=by
    intro i hi j hj eq
    obtain ⟨u,hi0,hu,hi'⟩:=h i hi
    obtain ⟨v,hj0,hv,hj'⟩:=h j hj
    have :=(reciprocal_difference_factor i u e hi0 hu he hi').1
    have :=(reciprocal_difference_factor j v e hj0 hv he hj').1
    change e-i=e-j at eq
    omega
  rw [←Finset.card_image_of_injOn hinj]
  exact Finset.card_le_card hsub

#print axioms inverse_difference_rigidity
#print axioms reciprocal_difference_factor
#print axioms reciprocal_difference_divisor_bound
end Erdos287
