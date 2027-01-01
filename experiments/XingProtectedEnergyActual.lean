import XingSixPrimeBasePool
import XingProtectedGlobalEnergy
open Filter
open scoped Topology BigOperators
namespace Erdos287
open Classical
noncomputable local instance (p : Prop) : Decidable p := Classical.propDecidable p
set_option maxHeartbeats 500000

/-- Both the base and carrier pools are now constructed from explicit
global interval and scale parameters. -/
theorem xing_protected_energy_actual (D c cA d:ℕ) (hD:0<D) :
    ∃ N:ℕ,∀ z h y w t Y X Z L M H R k J:ℕ,∀ B:Finset ℕ,∀ f:ℤ,
      N≤z→N≤h-y→y≤h→2^h≤H→H<2^(h+1)→
      0<w→w≤Nat.log 2 (h-y)+1→2*(h/w+1)≤t→2^t≤Y→
      0<Y→Y≤2^y→17*J+1<L→0<L→0<J→J≤2^(d*(Nat.log 2 (h-y)+1))→4*2^c≤2^(h-y)→
      0<k→(k+1)^(k*2^k)*M≤R^k→
      0<X→X≤Z→2^z≤Z→Z<2^(z+1)→Z≤2^cA*(Z-X)→
      2^(2*(z/(Nat.log 2 z+1)+1))≤Y→
      L≤X*H→Z*H≤M→2^c*L≤(2^c-1)*(X*H)→
      (Z:ℤ)<2*f→2*f+(Z:ℤ)<2*(xingOddLCM Y:ℤ)→
      let S:Finset ℕ:=(Finset.Icc L M).filter fun n=>0<n∧n∣xingOddLCM Y∧∀ q j:ℕ,q.Prime→0<j→j≤J→n-1≠j*q∧n+1≠j*q
      (2:ℚ)^(z-z/D)*2^((h-y)-h/D)≤R*(B.card+(H:ℚ)^2*∑ n∈S\B,((2:ℚ)*(xingDist f n).toNat/n)^2) := by
  classical
  obtain ⟨N1,hN1⟩:=xing_protected_global_energy D c d hD
  obtain ⟨N2,hN2⟩:=eventually_atTop.mp (xing_six_prime_base_pool D cA hD)
  refine ⟨max N1 N2,?_⟩
  intro z h y w t Y X Z L M H R k J B f hNz hNh hy hHlo hHhi hw hlog ht hTY hY hYy hLJ hL hJ hJb hvbig hk hR hX hXZ hzlo hzhi hwidth hbY hbL hbM hbC hf hQ
  dsimp
  obtain ⟨A,hcount,hA⟩:=hN2 z ((le_max_right _ _).trans hNz) Y X Z L M H (2^c) f hX hXZ hzlo hzhi hwidth hbY hbL hbM (by positivity) hbC hf hQ
  have hh:=hN1 h y w t Y L M H (2^((h-y)-h/D)) R k J A B f hy ((le_max_left _ _).trans hNh) hHlo hHhi hw hlog ht hTY hY hYy hLJ hL hJ hJb hvbig le_rfl hk hR hA
  have hcountR:(2:ℚ)^(z-z/D)≤A.card:=by exact_mod_cast hcount
  exact (mul_le_mul_of_nonneg_right hcountR (by positivity : (0:ℚ)≤2^((h-y)-h/D))).trans (by simpa using hh)

#print axioms xing_protected_energy_actual
end Erdos287
