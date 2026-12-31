import CompactDemandGridWrapBudget
import DivisorPowerBudget
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem inverse_grid_wrap_uniform (p K E t k:ℕ) [Fact p.Prime] (A:Finset ℕ)
    (hE:0 < E) (hEb:E≤K) (hp:K < p) (ht:0 < t) (htb:t≤4*E) (hk:0 < k)
    (h:∀ i∈A,∃ j:ℕ,0 < i ∧ i≤K ∧ 0 < j ∧ j≤K ∧
      (i:ZMod p)⁻¹-(j:ZMod p)⁻¹=(t:ZMod p)*(E:ZMod p)⁻¹):
    ∃ B:ℕ, B^k≤(k+1)^(k*2^k)*(E^2+20*E^2*K^2) ∧
      A.card≤2*(2*(5*E*K^2/p)+1)*B := by
  classical
  let M:=5*E*K^2/p
  let T:=Finset.Icc (-(M:ℤ)) (M:ℤ)
  let N:ℤ→ℤ:=fun m=>-(E:ℤ)^2-(t:ℤ)*p*m
  let B:=T.sup (fun m=>(N m).natAbs.divisors.card)
  have hbound (m:ℤ) (hm:m∈T):(N m).natAbs≤E^2+20*E^2*K^2:=by
    have hm':m.natAbs≤M:=by
      obtain ⟨h1,h2⟩:=Finset.mem_Icc.mp hm
      omega
    have hpM:p*M≤5*E*K^2:=by
      dsimp [M]
      rw [Nat.mul_comm p]; exact Nat.div_mul_le_self (5*E*K^2) p
    have h1:t*p*m.natAbs≤20*E^2*K^2:=by
      calc
        _≤(4*E)*(p*M):=by
          calc
            _=t*(p*m.natAbs):=by ring
            _≤_:=Nat.mul_le_mul htb (Nat.mul_le_mul_left p hm')
        _≤(4*E)*(5*E*K^2):=Nat.mul_le_mul_left _ hpM
        _=_:=by ring
    dsimp [N]
    have hh:=Int.natAbs_sub_le (-(E:ℤ)^2) ((t:ℤ)*p*m)
    simp only [Int.natAbs_neg,Int.natAbs_pow,Int.natAbs_mul,Int.natAbs_natCast] at hh
    exact hh.trans (Nat.add_le_add_left h1 _)
  have hB:B^k≤(k+1)^(k*2^k)*(E^2+20*E^2*K^2):=by
    have hne:T.Nonempty:=⟨0,Finset.mem_Icc.mpr (by constructor <;> simp)⟩
    obtain ⟨m,hm,hmB⟩:=Finset.exists_mem_eq_sup T hne (fun m=>(N m).natAbs.divisors.card)
    change B=(N m).natAbs.divisors.card at hmB
    rw [hmB]
    by_cases hn:N m=0
    · simp [hn,zero_pow hk.ne']
    · exact (divisor_power_budget _ k (by omega) hk).trans (Nat.mul_le_mul_left _ (hbound m hm))
  refine ⟨B,hB,?_⟩
  have hbudget:=inverse_grid_wrap_budget p K E t A hE hEb hp ht htb h
  change A.card≤∑ m∈T,2*(N m).natAbs.divisors.card at hbudget
  have hcard:T.card=2*M+1:=by
    dsimp [T]
    rw [Int.card_Icc]
    omega
  calc
    _≤∑ m∈T,2*(N m).natAbs.divisors.card:=hbudget
    _≤∑ _m∈T,2*B:=by
      apply Finset.sum_le_sum
      intro m hm
      exact Nat.mul_le_mul_left _ (Finset.le_sup (f:=fun m=>(N m).natAbs.divisors.card) hm)
    _=2*(2*M+1)*B:=by rw [Finset.sum_const,nsmul_eq_mul,hcard]; simp only [Nat.cast_ofNat, Nat.cast_id]; ring

#print axioms inverse_grid_wrap_uniform
end Erdos287
