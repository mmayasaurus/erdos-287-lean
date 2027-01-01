import XingBasePoolSupply
open Filter
open scoped Topology BigOperators
namespace Erdos287
set_option maxHeartbeats 500000

/-- Both the base and carrier pools are now constructed from explicit
global interval and scale parameters. -/
theorem xing_global_energy_actual (D c cA:ℕ) (hD:0<D) :
    ∃ N:ℕ,∀ z h y w t Y X Z L M H R k:ℕ,∀ B:Finset ℕ,∀ f:ℤ,
      N≤z→N≤h-y→y≤h→2^h≤H→H<2^(h+1)→
      0<w→w≤Nat.log 2 (h-y)+1→2*(h/w+1)≤t→2^t≤Y→
      0<Y→Y≤2^y→0<L→4*2^c≤2^(h-y)→
      0<k→(k+1)^(k*2^k)*M≤R^k→
      0<X→X≤Z→2^z≤Z→Z<2^(z+1)→Z≤2^cA*(Z-X)→
      2^(2*(z/(Nat.log 2 z+1)+1))≤Y→
      L≤X*H→Z*H≤M→2^c*L≤(2^c-1)*(X*H)→
      (Z:ℤ)<2*f→2*f+(Z:ℤ)<2*(xingOddLCM Y:ℤ)→
      let S:Finset ℕ:=(Finset.Icc L M).filter fun n=>0<n∧n∣xingOddLCM Y
      (2:ℚ)^(z-z/D)*2^((h-y)-h/D)≤R*(B.card+(H:ℚ)^2*∑ n∈S\B,((2:ℚ)*(xingDist f n).toNat/n)^2) := by
  classical
  obtain ⟨N1,hN1⟩:=xing_global_carrier_energy D c hD
  obtain ⟨N2,hN2⟩:=eventually_atTop.mp (xing_base_pool_supply D cA hD)
  refine ⟨max N1 N2,?_⟩
  intro z h y w t Y X Z L M H R k B f hNz hNh hy hHlo hHhi hw hlog ht hTY hY hYy hL hvbig hk hR hX hXZ hzlo hzhi hwidth hbY hbL hbM hbC hf hQ
  dsimp
  obtain ⟨A,hcount,hA⟩:=hN2 z ((le_max_right _ _).trans hNz) Y X Z L M H (2^c) f hX hXZ hzlo hzhi hwidth hbY hbL hbM (by positivity) hbC hf hQ
  have hh:=hN1 h y w t Y L M H (2^((h-y)-h/D)) R k A B f hy ((le_max_left _ _).trans hNh) hHlo hHhi hw hlog ht hTY hY hYy hL hvbig le_rfl hk hR hA
  have hcountR:(2:ℚ)^(z-z/D)≤A.card:=by exact_mod_cast hcount
  exact (mul_le_mul_of_nonneg_right hcountR (by positivity : (0:ℚ)≤2^((h-y)-h/D))).trans (by simpa using hh)

#print axioms xing_global_energy_actual
end Erdos287
