import CompactEffectiveAligned
import CompactGenericUnconditional
open scoped BigOperators
namespace Erdos287.FreeLayerLift.TopMenuFamily
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem effective_near_one (F:TopMenuFamily) (N:ℕ) :
    ∃ B>N, B≤15*2^((100*(F.primes.sup id))^F.primes.card*(((1000*(F.cap*F.primes.card+1))*(N+1))^2+N+1000+F.primes.sup id+21)) ∧ ∃ S⊆Finset.Icc ((B+4)/5) B, compactGapSafe S ((B+4)/5) B ∧
      (∀ p∈F.primes,(p:ℤ)^(Nat.log p B)∣∑ d∈S,((Erdos287.FreeLayerLift.evenD B/d:ℕ):ℤ)) ∧
      |bandMass S-1|≤(1:ℚ)/(N+1) := by
  obtain ⟨B,e,hN,hbound,h2,h20,hlo,hpos,hpw,hhi⟩:=F.effective_aligned_endpoints (((1000*(F.cap*F.primes.card+1))*(N+1))^2+N+1000)
  have hB:1000≤B:=by omega
  have hBig:((1000*(F.cap*F.primes.card+1))*(N+1))^2≤B:=by omega
  obtain ⟨a,ha⟩:=h20
  have hAeq:(B+4)/5=4*a:=by omega
  have hB':B=20*a:=ha
  have ha':0<a:=by omega
  have haQ:(0:ℚ)<a:=by exact_mod_cast ha'
  have hm:=Erdos287.FreeLayerLift.mandatory_quarter_mass a ha'
  have hm':bandMass (mandatoryBand ((B+4)/5) B)≤1:=by
    rw [hAeq,hB']
    apply hm.trans
    have hh:(2:ℚ)/(4*(a:ℚ))≤1/24:=by
      apply (div_le_iff₀ (by positivity : (0:ℚ)<4*(a:ℚ))).2
      have h:(50:ℚ)≤a:=by exact_mod_cast (show 50≤a by omega)
      linarith
    linarith
  have hbud:=F.bounded_budget B N e hBig hpw
  let Z:=∑ p∈F.primes,F.cap*e p
  let K:=F.cap*F.primes.card
  have hZ:Z*1000*(N+1)≤B:=by
    change Z*(1000*(K+1)*(N+1))≤K*B at hbud
    have hh:Z*1000*(N+1)*(K+1)≤K*B:=by nlinarith only [hbud]
    by_contra! hc
    have hmul:=Nat.mul_lt_mul_of_pos_right hc (show 0<K+1 by omega)
    nlinarith
  have hs:Z*100≤B:=by
    have hh:=Nat.mul_le_mul_left Z (show 100≤1000*(N+1) by omega)
    exact hh.trans (by convert hZ using 1 <;> ring)
  have hf:=F.aligned_nonreserve_mass B e hB ⟨a,ha⟩ hlo hhi hs
  obtain ⟨S,hS,hg,hmod,herr⟩:=F.bounded_near_one B e hpos hpw hlo hhi hB hm' hf
  refine ⟨B,by omega,hbound,S,hS,hg,?_,?_⟩
  · intro p hp
    rw [Nat.log_eq_of_pow_le_of_lt_pow (hpw p hp) (hhi p hp)]
    exact hmod p hp
  · apply herr.trans
    have hNq:(0:ℚ)<(N:ℚ)+1:=by positivity
    have hAq:(0:ℚ)<((B+4)/5:ℕ):=by exact_mod_cast (show 0<(B+4)/5 by omega)
    have hEq: (B:ℚ)=5*(((B+4)/5:ℕ):ℚ):=by exact_mod_cast (show B=5*((B+4)/5) by omega)
    have hbudq : (Z:ℚ)*1000*((N:ℚ)+1)≤B:=by exact_mod_cast hZ
    have hnBq:(1000:ℚ)*((N:ℚ)+1)≤B:=by
      have h0:1000*(N+1)≤1000*(K+1)*(N+1):=by
        have hh:=Nat.mul_le_mul_right (1000*(N+1)) (show 1≤K+1 by omega)
        nlinarith only [hh]
      have h1:1000*(K+1)*(N+1)≤(1000*(K+1)*(N+1))^2:=by
        let u:=1000*(K+1)*(N+1)
        have hu:0<u:=by dsimp [u];positivity
        change u≤u^2
        exact (by simpa [pow_two] using Nat.mul_le_mul_right u hu)
      have h:=h0.trans h1
      exact_mod_cast (h.trans hBig)
    rw [div_le_div_iff₀ hAq hNq,Nat.cast_add,Nat.cast_one]
    change (1+(Z:ℚ))*((N:ℚ)+1)≤_
    nlinarith


#print axioms effective_near_one
end Erdos287.FreeLayerLift.TopMenuFamily
