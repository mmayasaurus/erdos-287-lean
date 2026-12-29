import CompactBoundedMargins
import CompactDescendingNearOne
import CompactDescendingAligned
open scoped BigOperators
namespace Erdos287.FreeLayerLift.DescendingTopFamily
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem generic_exp_square_le (p e:ℕ) (hp:13≤p):e^2≤p^e:=by
  induction e with
  | zero => simp
  | succ e ih =>
    change (e+1)^2≤p^e*p
    
    by_cases he:e=0
    · simp [he];omega
    · have h1:=Nat.mul_le_mul_right (p^e) hp
      have h2:=Nat.mul_le_mul_left 13 ih
      have he1:1≤e:=by omega
      have h3:(e+1)^2≤13*e^2:=by nlinarith
      exact h3.trans (h2.trans (by simpa [Nat.mul_comm] using h1))

theorem bounded_budget (F:DescendingTopFamily) (B N:ℕ) (e:ℕ→ℕ) (hB:((1000*(F.cap*F.primes.card+1))*(N+1))^2≤B)
    (hpw:∀ p∈F.primes,p^(e p)≤B):
    (∑ p∈F.primes,F.cap*e p)* ((1000*(F.cap*F.primes.card+1))*(N+1)) ≤ F.cap*F.primes.card*B := by
  let C:=(1000*(F.cap*F.primes.card+1))*(N+1)
  have hh:∀ p∈F.primes,e p*C≤B:=by
    intro p hp
    have he: (e p)^2 ≤ B :=(generic_exp_square_le p (e p) (F.min_prime p hp)).trans (hpw p hp)
    by_contra! hn
    have hc:C^2≤B:=hB
    have h1:0≤(e p-C)*(e p-C):=Nat.zero_le _
    have eq:(e p*C)^2=(e p)^2*C^2:=by ring
    have h2: (e p)^2*C^2≤B*B:=Nat.mul_le_mul he hc
    have h3:=Nat.pow_lt_pow_left hn (by decide:2≠0)
    rw [eq,pow_two] at h3
    omega
  rw [Finset.sum_mul]
  calc
    (∑ p∈F.primes,F.cap*e p*C) ≤ ∑ _p∈F.primes,F.cap*B := by
      apply Finset.sum_le_sum
      intro p hp
      have h:=hh p hp
      nlinarith
    _=F.cap*F.primes.card*B:=by simp;ring

theorem aligned_nonreserve_mass (F:DescendingTopFamily) (B:ℕ) (e:ℕ→ℕ) (hB:1000≤B) (h20:20∣B)
    (hlo:∀ p∈F.primes,90*p^(e p+1)<100*B) (hhi:∀ p∈F.primes,B<p^(e p+1))
    (hsmall:(∑ p∈F.primes,F.cap*e p)*100≤B):
    1≤bandMass ((Finset.Icc ((B+4)/5) B)\F.boundedPool e) := by
  let A:ℕ:=(B+4)/5
  obtain ⟨a,ha⟩:=h20
  have he:B=5*A:=by dsimp [A];omega
  have hA:0<A:=by dsimp [A];omega
  have haQ:(0:ℚ)<A:=by exact_mod_cast hA
  have h := Erdos287.FreeLayerLift.full_five_mass A hA
  rw [←he] at h
  let V:=Finset.Icc A B
  let P:=F.boundedPool e
  have hPF:P⊆V:=by
    intro d hd
    have hg:=F.bounded_pool_geometry B e hlo hhi hB d hd
    exact Finset.mem_Icc.mpr ⟨hg.1.le,hg.2.1.le⟩
  have hb:=bandMass_le_card P A hA (fun d hd=>(Finset.mem_Icc.mp (hPF hd)).1)
  have hc:=F.bounded_pool_card e
  have hss : (P.card:ℚ)≤(B:ℚ)/100:=by
    have hh: (↑(∑ p∈F.primes,F.cap*e p:ℕ):ℚ)*100≤(B:ℚ):=by exact_mod_cast hsmall
    have hcc:(P.card:ℚ)≤(↑(∑ p∈F.primes,F.cap*e p:ℕ):ℚ):=by exact_mod_cast hc
    linarith
  have hb':bandMass P≤(1/20:ℚ):=by
    have hEq:(B:ℚ)=5*A:=by exact_mod_cast he
    apply hb.trans
    apply (div_le_iff₀ haQ).2
    linarith
  have hs:=Finset.sum_sdiff (f:=fun d:ℕ=>(1:ℚ)/d) hPF
  change bandMass (V\P)+bandMass P=bandMass V at hs
  change 1≤bandMass (V\P)
  change (77/60:ℚ)≤bandMass V at h
  linarith

theorem bounded_arbitrarily_near_one (F:DescendingTopFamily) (N:ℕ) :
    ∃ B>N, ∃ S⊆Finset.Icc ((B+4)/5) B, compactGapSafe S ((B+4)/5) B ∧
      (∀ p∈F.primes,(p:ℤ)^(Nat.log p B)∣∑ d∈S,((Erdos287.FreeLayerLift.evenD B/d:ℕ):ℤ)) ∧
      |bandMass S-1|≤(1:ℚ)/(N+1) := by
  obtain ⟨B,e,hN,h2,h20,hlo,hpos,hpw,hhi⟩:=F.bounded_aligned_endpoints (((1000*(F.cap*F.primes.card+1))*(N+1))^2+N+1000)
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
  refine ⟨B,by omega,S,hS,hg,?_,?_⟩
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
        nlinarith
      have h:=h0.trans h1
      exact_mod_cast (h.trans hBig)
    rw [div_le_div_iff₀ hAq hNq,Nat.cast_add,Nat.cast_one]
    change (1+(Z:ℚ))*((N:ℚ)+1)≤_
    nlinarith

#print axioms bounded_arbitrarily_near_one
end Erdos287.FreeLayerLift.DescendingTopFamily
