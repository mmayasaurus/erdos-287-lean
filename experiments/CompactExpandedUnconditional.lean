import CompactBoundedMargins
import CompactExpandedNearOne
import CompactExpandedAligned
open scoped BigOperators
namespace Erdos287.FreeLayerLift.Expanded
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem exp_square_le (p e:ℕ) (hp:13≤p):e^2≤p^e:=by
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

theorem bounded_budget (B N:ℕ) (e:ℕ→ℕ) (hB:(10000*(N+1))^2≤B)
    (hpw:∀ p∈evenBasePrimes,p^(e p)≤B):
    (∑ p∈evenBasePrimes,10*e p)* (10000*(N+1)) ≤ 250*B := by
  let C:=10000*(N+1)
  have hh:∀ p∈evenBasePrimes,e p*C≤B:=by
    intro p hp
    have he: (e p)^2 ≤ B :=(exp_square_le p (e p) (evenBaseMin p hp)).trans (hpw p hp)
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
    (∑ p∈evenBasePrimes,10*e p*C) ≤ ∑ _p∈evenBasePrimes,10*B := by
      apply Finset.sum_le_sum
      intro p hp
      have h:=hh p hp
      nlinarith
    _=250*B:=by simp [evenBasePrimes];ring

theorem aligned_nonreserve_mass (B:ℕ) (e:ℕ→ℕ) (hB:1000≤B) (h20:20∣B)
    (hlo:∀ p∈evenBasePrimes,90*p^(e p+1)<100*B) (hhi:∀ p∈evenBasePrimes,B<p^(e p+1))
    (hsmall:(∑ p∈evenBasePrimes,10*e p)*10000≤250*B):
    1≤bandMass ((Finset.Icc ((B+4)/5) B)\boundedPool e) := by
  let A:ℕ:=(B+4)/5
  obtain ⟨a,ha⟩:=h20
  have he:B=5*A:=by dsimp [A];omega
  have hA:0<A:=by dsimp [A];omega
  have haQ:(0:ℚ)<A:=by exact_mod_cast hA
  have h := Erdos287.FreeLayerLift.full_five_mass A hA
  rw [←he] at h
  let F:=Finset.Icc A B
  let P:=boundedPool e
  have hPF:P⊆F:=by
    intro d hd
    have hg:=bounded_pool_geometry B e hlo hhi hB d hd
    exact Finset.mem_Icc.mpr ⟨hg.1.le,hg.2.1.le⟩
  have hb:=bandMass_le_card P A hA (fun d hd=>(Finset.mem_Icc.mp (hPF hd)).1)
  have hc:=bounded_pool_card e
  have hss : (P.card:ℚ)≤(250:ℚ)*B/10000:=by
    have hq: (∑ p∈evenBasePrimes,10*e p:ℕ)≤250*B :=by omega
    have hh: (↑(∑ p∈evenBasePrimes,10*e p:ℕ):ℚ )*10000≤250*(B:ℚ):=by exact_mod_cast hsmall
    have hcc:(P.card:ℚ)≤(↑(∑ p∈evenBasePrimes,10*e p:ℕ):ℚ):=by exact_mod_cast hc
    linarith
  have hb':bandMass P≤(1/8:ℚ):=by
    have hEq:(B:ℚ)=5*A:=by exact_mod_cast he
    apply hb.trans
    apply (div_le_iff₀ haQ).2
    linarith
  have hs:=Finset.sum_sdiff (f:=fun d:ℕ=>(1:ℚ)/d) hPF
  change bandMass (F\P)+bandMass P=bandMass F at hs
  change 1≤bandMass (F\P)
  change (77/60:ℚ)≤bandMass F at h
  linarith

theorem bounded_arbitrarily_near_one (N:ℕ) :
    ∃ B>N, ∃ S⊆Finset.Icc ((B+4)/5) B, compactGapSafe S ((B+4)/5) B ∧
      (∀ p∈evenBasePrimes,(p:ℤ)^(Nat.log p B)∣∑ d∈S,((evenD B/d:ℕ):ℤ)) ∧
      |bandMass S-1|≤(1:ℚ)/(N+1) := by
  obtain ⟨B,e,hN,h2,h20,hlo,hpos,hpw,hhi⟩:=bounded_aligned_endpoints ((10000*(N+1))^2+N+1000)
  have hB:1000≤B:=by omega
  have hBig:(10000*(N+1))^2≤B:=by omega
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
  have hbud:=bounded_budget B N e hBig hpw
  have hs:(∑ p∈evenBasePrimes,10*e p)*10000≤250*B:=by
    have h:=Nat.mul_le_mul_left (∑ p∈evenBasePrimes,10*e p) (show 10000≤10000*(N+1) by omega)
    exact h.trans hbud
  have hf:=aligned_nonreserve_mass B e hB ⟨a,ha⟩ hlo hhi hs
  obtain ⟨S,hS,hg,hmod,herr⟩:=bounded_near_one B e hpos hpw hlo hhi hB hm' hf
  refine ⟨B,by omega,S,hS,hg,?_,?_⟩
  · intro p hp
    rw [Nat.log_eq_of_pow_le_of_lt_pow (hpw p hp) (hhi p hp)]
    exact hmod p hp
  · apply herr.trans
    have hNq:(0:ℚ)<(N:ℚ)+1:=by positivity
    have hAq:(0:ℚ)<((B+4)/5:ℕ):=by exact_mod_cast (show 0<(B+4)/5 by omega)
    have hEq: (B:ℚ)=5*(((B+4)/5:ℕ):ℚ):=by exact_mod_cast (show B=5*((B+4)/5) by omega)
    have hbudq : (↑(∑ p∈evenBasePrimes,10*e p:ℕ):ℚ)*(10000*((N:ℚ)+1))≤250*(B:ℚ):=by exact_mod_cast hbud
    have hnB:N+1≤B/10000:=by
      have h1:10000*(N+1)≤(10000*(N+1))^2:=by nlinarith [Nat.zero_le N]
      omega
    have hnBq:(10000:ℚ)*((N:ℚ)+1)≤B:=by exact_mod_cast (show 10000*(N+1)≤B by omega)
    rw [div_le_div_iff₀ hAq hNq,Nat.cast_add,Nat.cast_one]
    nlinarith

#print axioms bounded_arbitrarily_near_one
end Erdos287.FreeLayerLift.Expanded
