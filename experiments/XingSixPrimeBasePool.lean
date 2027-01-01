import XingFixedAvoidBasePool
open Filter
open scoped Topology BigOperators
namespace Erdos287

/-- All six tag primes are absent from the base factors at no
asymptotic loss. This supplies the starting base pool for the
complementary tagged row construction. -/
theorem xing_six_prime_base_pool (D c:ℕ) (hD:0<D):
    ∀ᶠ z:ℕ in atTop,∀ Y X Z L M H C:ℕ,∀ f:ℤ,
      0<X→X≤Z→2^z≤Z→Z<2^(z+1)→Z≤2^c*(Z-X)→
      2^(2*(z/(Nat.log 2 z+1)+1))≤Y→
      L≤X*H→Z*H≤M→0<C→C*L≤(C-1)*(X*H)→
      (Z:ℤ)<2*f→2*f+(Z:ℤ)<2*(xingOddLCM Y:ℤ)→
      ∃ A:Finset ℕ,2^(z-z/D)≤A.card ∧
        ∀ m∈A,0<m∧Odd m∧L≤m*H∧m*H≤M∧m*H≤C*(m*H-L)∧
          (m:ℤ)<2*f∧2*f+(m:ℤ)<2*(xingOddLCM Y:ℤ)∧
          (∀ p:ℕ,p.Prime→p∣m→m.factorization p≤1∧p^2≤Y)∧
          ¬3∣m∧¬5∣m∧¬7∣m∧¬11∣m∧¬13∣m∧¬17∣m := by
  filter_upwards [xing_base_pool_supply_fixed_avoid D c (3*5*7*11*13*17) 18 hD (by decide) (by decide)] with z hz
  intro Y X Z L M H C f hX hXZ hzlo hzhi hw hY hL hM hCp hC hf hQ
  obtain ⟨A,hA,hprop⟩:=hz Y X Z L M H C f hX hXZ hzlo hzhi hw hY hL hM hCp hC hf hQ
  refine ⟨A,hA,?_⟩
  intro m hm
  obtain ⟨hm0,hmo,hmc,hLm,hMm,hw',hmf,hf',hp⟩:=hprop m hm
  have hnot (p:ℕ) (hpd:p∣3*5*7*11*13*17) (hp1:p≠1):¬p∣m:=by
    intro hd
    have h:p∣1:=by rw [←hmc];exact Nat.dvd_gcd hd hpd
    exact hp1 (Nat.dvd_one.mp h)
  exact ⟨hm0,hmo,hLm,hMm,hw',hmf,hf',hp,hnot 3 (by decide) (by decide),hnot 5 (by decide) (by decide),hnot 7 (by decide) (by decide),hnot 11 (by decide) (by decide),hnot 13 (by decide) (by decide),hnot 17 (by decide) (by decide)⟩

#print axioms xing_six_prime_base_pool
end Erdos287
