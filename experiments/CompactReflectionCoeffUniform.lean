import CompactReflectionCoeffBudget
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem coeff_divisor_power_bound (p K B W k:ℕ) (a:ℤ) (b:ℕ) (t:ℤ)
    (hk:0 < k) (ha:a.natAbs≤W) (hb:b≤B)
    (ht:t.natAbs≤(W*K^2+2*B*K)/p):
    (( (b:ℤ)^2+a*p*t).natAbs.divisors.card)^k
      ≤ (k+1)^(k*2^k)*(B^2+W*(W*K^2+2*B*K)) := by
  let N:ℤ:=(b:ℤ)^2+a*p*t
  change N.natAbs.divisors.card^k≤_
  by_cases hz:N=0
  · simp [hz,zero_pow hk.ne']
  · have hpos:0 < N.natAbs:=by omega
    have hN:N.natAbs≤B^2+W*(W*K^2+2*B*K):=by
      dsimp [N]
      calc
        _≤((b:ℤ)^2).natAbs+(a*p*t).natAbs:=Int.natAbs_add_le _ _
        _=b^2+a.natAbs*p*t.natAbs:=by simp [Int.natAbs_pow,Int.natAbs_mul]
        _≤B^2+W*(p*((W*K^2+2*B*K)/p)):=by
          rw [mul_assoc]
          exact Nat.add_le_add (Nat.pow_le_pow_left hb _) (Nat.mul_le_mul ha (Nat.mul_le_mul_left _ ht))
        _≤_:=Nat.add_le_add_left (Nat.mul_le_mul_left _ (by simpa [Nat.mul_comm] using Nat.div_mul_le_self (W*K^2+2*B*K) p)) _
    exact (divisor_power_budget _ k hpos hk).trans (Nat.mul_le_mul_left _ hN)

theorem inverse_coeff_uniform (p K B W k:ℕ) [Fact p.Prime] (A:Finset ℕ)
    (hp:K < p) (c:ZMod p) (hc:c≠0)
    (hB:0 < B) (hBp:B < p) (hW:0 < W) (hcover:p≤B*W) (hk:0 < k)
    (h:∀ i∈A,∃ j:ℕ,0 < i ∧ i≤K ∧ 0 < j ∧ j≤K ∧
      (i:ZMod p)⁻¹+(j:ZMod p)⁻¹=c):
    A.card^k≤(2*(2*((W*K^2+2*B*K)/p)+1))^k*
      ((k+1)^(k*2^k)*(B^2+W*(W*K^2+2*B*K))) := by
  classical
  obtain ⟨a,b,ha,haW,hb,hbB,hcast,hbudget⟩:=inverse_coeff_budget p K B W A hp c hc hB hBp hW hcover h
  let M:ℕ:=(W*K^2+2*B*K)/p
  let T:=Finset.Icc (-(M:ℤ)) (M:ℤ)
  let d:ℤ→ℕ:=fun t=>((b:ℤ)^2+a*p*t).natAbs.divisors.card
  let L:=T.sup d
  have hcT:T.card=2*M+1:=by dsimp [T]; rw [Int.card_Icc]; omega
  have hT:T.Nonempty:=⟨0,Finset.mem_Icc.mpr (by omega)⟩
  obtain ⟨t,ht,he⟩:=Finset.exists_mem_eq_sup T hT d
  have ht':t.natAbs≤M:=by
    have hh:=Finset.mem_Icc.mp ht
    omega
  have hL:L^k≤(k+1)^(k*2^k)*(B^2+W*(W*K^2+2*B*K)):=by
    change (T.sup d)^k≤_
    rw [he]
    exact coeff_divisor_power_bound p K B W k a b t hk haW.le hbB ht'
  have hsum:A.card≤2*T.card*L:=by
    change A.card≤∑ t∈T,2*d t at hbudget
    calc
      _≤∑ t∈T,2*d t:=hbudget
      _≤∑ _∈T,2*L:=Finset.sum_le_sum (fun t ht=>Nat.mul_le_mul_left _ (Finset.le_sup (f:=d) ht))
      _=_:=by simp [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
  rw [hcT] at hsum
  calc
    _≤(2*(2*M+1)*L)^k:=Nat.pow_le_pow_left hsum _
    _=(2*(2*M+1))^k*L^k:=by rw [mul_pow]
    _≤_:=Nat.mul_le_mul_left _ hL

#print axioms coeff_divisor_power_bound
#print axioms inverse_coeff_uniform
end Erdos287
