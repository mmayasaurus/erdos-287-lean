import XingFixedAvoidNearFull
import XingTwoPowerFactorBound
open Filter
open scoped Topology BigOperators
namespace Erdos287
set_option maxHeartbeats 500000

/-- Supply the base factors in precisely the original carrier geometry.
The high-frequency window is a single upper-bound condition on the
largest base rather than one hypothesis per base. -/
theorem xing_base_pool_supply_fixed_avoid (D c G B:ℕ) (hD:0<D) (hG:0<G) (hGB:G≤2^B) :
    ∀ᶠ z:ℕ in atTop,∀ Y X Z L M H C:ℕ,∀ f:ℤ,
      0<X→X≤Z→2^z≤Z→Z<2^(z+1)→Z≤2^c*(Z-X)→
      2^(2*(z/(Nat.log 2 z+1)+1))≤Y→
      L≤X*H→Z*H≤M→0<C→C*L≤(C-1)*(X*H)→
      (Z:ℤ)<2*f→2*f+(Z:ℤ)<2*(xingOddLCM Y:ℤ)→
      ∃ A:Finset ℕ,2^(z-z/D)≤A.card ∧
        ∀ m∈A,0<m∧Odd m∧m.Coprime G∧L≤m*H∧m*H≤M∧m*H≤C*(m*H-L)∧
          (m:ℤ)<2*f∧2*f+(m:ℤ)<2*(xingOddLCM Y:ℤ)∧
          (∀ p:ℕ,p.Prime→p∣m→m.factorization p≤1∧p^2≤Y) := by
  filter_upwards [xing_fixed_avoid_near_full G B c D hG hGB hD,eventually_ge_atTop (1:ℕ)] with z hz _
  intro Y X Z L M H C f hX hXZ hzlo hzhi hw hY hL hM hCp hC hf hQ
  obtain ⟨A,hcount,hA⟩:=hz Z X hX hXZ hzlo hzhi hw
  refine ⟨A,hcount,?_⟩
  intro m hm
  obtain ⟨hm0,hmo,hmc,hmlo,hmhi,hmf⟩:=hA m hm
  have hLm:L≤m*H:=hL.trans (Nat.mul_le_mul_right _ hmlo)
  have hMm:m*H≤M:=(Nat.mul_le_mul_right _ hmhi).trans hM
  have hh:C*L≤(C-1)*(m*H):=hC.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hmlo))
  have hwidth:m*H≤C*(m*H-L):=by
    have hsub:C*(m*H-L)=C*(m*H)-C*L:=Nat.mul_sub_left_distrib _ _ _
    rw [hsub]
    have he:(C-1)*(m*H)+(m*H)=C*(m*H):=by
      calc
        _= (C-1+1)*(m*H):=by ring
        _= _:=by rw [show C-1+1=C by omega]
    omega
  have hi:(m:ℤ)≤Z:=by exact_mod_cast hmhi
  exact ⟨hm0,hmo,hmc,hLm,hMm,hwidth,hi.trans_lt hf,by omega,fun p hp hpm=>⟨(hmf p hp hpm).1,xing_variable_square_threshold z Y hY p (hmf p hp hpm).2⟩⟩

#print axioms xing_base_pool_supply_fixed_avoid
end Erdos287
