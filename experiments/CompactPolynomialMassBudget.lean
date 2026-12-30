import CompactDeepBaseCard
open scoped BigOperators
namespace Erdos287.FreeLayerLift
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- For polynomially accurate near-misses (N=H), the non-geometric
factor in the endpoint bound has a fixed polynomial bound. -/
theorem polynomial_mass_budget (A F H K:ℕ) (hH:3≤H) (hK:K≤(H+1)*(H+8)):
    let Q:=10000*(H+1)
    1000+H+F*(H+1)^15+A*(H+1)^5*Q+Q+H+
      16*(K*Q+1)*(Nat.log 2 (K*Q+1)+1)+1 ≤
        (F+10000*A+100000000000+1)*(H+1)^15 := by
  let U:=H+1
  let Q:=10000*U
  change 1000+H+F*U^15+A*U^5*Q+Q+H+16*(K*Q+1)*(Nat.log 2 (K*Q+1)+1)+1≤_
  have hU:1≤U:=by dsimp [U];omega
  have hK':K≤3*U^2:=by
    dsimp [U] at *
    nlinarith
  have hQ:K*Q+1≤30001*U^3:=by
    have hh:=Nat.mul_le_mul_right Q hK'
    dsimp [Q] at *
    nlinarith [Nat.one_le_pow 3 U (by omega)]
  have hlog:Nat.log 2 (K*Q+1)+1≤K*Q+1:=by
    have hn:0<K*Q+1:=by omega
    have :=Nat.log_lt_self (b:=2) (x:=K*Q+1) (by omega)
    omega
  have hm:16*(K*Q+1)*(Nat.log 2 (K*Q+1)+1)≤16*(30001*U^3)*(30001*U^3):=Nat.mul_le_mul (Nat.mul_le_mul_left 16 hQ) (hlog.trans hQ)
  have hpow:U^6≤U^15:=Nat.pow_le_pow_right (by omega) (by decide)
  have hU15:U≤U^15:=by simpa using (Nat.pow_le_pow_right (show 0<U by omega) (show 1≤15 by decide):U^1≤U^15)
  have hconst:1≤U^15:=Nat.one_le_pow _ _ (by omega)
  have hA:A*U^5*Q≤10000*A*U^15:=by
    dsimp [Q]
    calc
      A*U^5*(10000*U)=10000*A*U^6:=by ring
      _≤_:=Nat.mul_le_mul_left _ hpow
  have hSmall:1000+H+Q+H+1≤12000*U^15:=by
    dsimp [Q]
    have h1:H≤U:=by dsimp [U];omega
    omega
  have hbig:1000+H+Q+H+1+16*(K*Q+1)*(Nat.log 2 (K*Q+1)+1)≤100000000000*U^15:=by
    have hm2:16*(30001*U^3)*(30001*U^3)≤20000000000*U^6:=by
      calc
        _=(16*30001*30001)*U^6:=by ring
        _≤_:=Nat.mul_le_mul_right _ (by decide)
    have hh:=hm.trans (hm2.trans (Nat.mul_le_mul_left _ hpow))
    omega
  change _≤(F+10000*A+100000000000+1)*U^15
  rw [Nat.add_mul,Nat.add_mul,Nat.add_mul,one_mul]
  omega
#print axioms polynomial_mass_budget
end Erdos287.FreeLayerLift
