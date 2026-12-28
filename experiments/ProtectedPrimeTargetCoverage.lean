import ProtectedPrimeColumnSupply
import PrimePoolFourierBudget
open scoped BigOperators
namespace Erdos287

/-- The actual protected prime pool satisfies complete reciprocal
target coverage whenever its cubic Fourier budget has strict slack. -/
theorem protected_prime_target_coverage (Q W R:ℕ) [NeZero Q]
    (J:Finset ℕ) (hW:1<W) (hH:2*W≤Q)
    (hJ:∀ j∈J,j.Prime ∧ W<j ∧ j≤2*W ∧ j.Coprime Q)
    (hR:Real.log ((2*W+2)*Q:ℕ)<((R:ℝ)+1)*Real.log W)
    (hN:2*Real.log (2*(Q:ℝ))≤(J.card:ℝ))
    (hN2:28*(R:ℝ)<J.card)
    (hN3:128*(R:ℝ)^2*(2*(W:ℝ))^2*Real.log (2*(Q:ℝ))<(J.card:ℝ)^3):
    ∀ r:ZMod Q,∃ S⊆J,(∑ j∈S,(j:ZMod Q)⁻¹)=r := by
  intro r
  by_contra! h
  have hh:=prime_pool_target_budget Q J (fun j=>(j:ZMod Q)⁻¹) W (2*W) R hW hH
    (fun j hj=>by
      obtain ⟨hp,hlo,hhi,hcop⟩:=hJ j hj
      exact ⟨hp,hlo.le,hhi,ZMod.coe_mul_inv_eq_one _ hcop⟩) hR r h
  push_cast at hh
  rcases hh with h1|h2|h3
  · linarith
  · linarith
  · linarith

/-- Use the density lower bound of the newly protected prime pool
directly in the Fourier conditions. -/
theorem protected_prime_target_from_density (Q W R:ℕ) [NeZero Q]
    (J:Finset ℕ) (hW:1<W) (hH:2*W≤Q)
    (hJ:∀ j∈J,j.Prime ∧ W<j ∧ j≤2*W ∧ j.Coprime Q)
    (hR:Real.log ((2*W+2)*Q:ℕ)<((R:ℝ)+1)*Real.log W)
    (hden:(W:ℝ)/(10*Real.log (2*(W:ℝ)))≤(J.card:ℝ))
    (hN:2*Real.log (2*(Q:ℝ))≤(W:ℝ)/(10*Real.log (2*(W:ℝ))))
    (hN2:28*(R:ℝ)<(W:ℝ)/(10*Real.log (2*(W:ℝ))))
    (hN3:128*(R:ℝ)^2*(2*(W:ℝ))^2*Real.log (2*(Q:ℝ))<((W:ℝ)/(10*Real.log (2*(W:ℝ))))^3):
    ∀ r:ZMod Q,∃ S⊆J,(∑ j∈S,(j:ZMod Q)⁻¹)=r := by
  have hw:0<(W:ℝ):=by positivity
  have hlog:0<Real.log (2*(W:ℝ)):=Real.log_pos (by exact_mod_cast (show 1<2*W by omega))
  apply protected_prime_target_coverage Q W R J hW hH hJ hR (hN.trans hden) (hN2.trans_le hden)
  exact hN3.trans_le (pow_le_pow_left₀ (by positivity) hden 3)

#print axioms protected_prime_target_coverage
#print axioms protected_prime_target_from_density
end Erdos287

open Filter Asymptotics
open scoped Topology
namespace Erdos287
/-- A deliberately generous fourth-root upper bound for log(2*n^5).
It supplies ample slack for all polynomial Fourier comparisons. -/
theorem eventual_log_column_scale:
    ∀ᶠ n:ℕ in atTop, Real.log (2*(n:ℝ)^5)≤(n:ℝ)^(1/4:ℝ) := by
  have hlog := isLittleO_log_rpow_rpow_atTop (1:ℝ) (show (0:ℝ)<1/4 by norm_num)
  have hbase:(fun x:ℝ=>Real.log x)=o[atTop](fun x:ℝ=>x^(1/4:ℝ)):=by simpa using hlog
  have hsmall:=hbase.bound (show (0:ℝ)<1/12 by norm_num)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hsmall,eventually_ge_atTop (16:ℕ)] with n hn hn16
  have hnR:(16:ℝ)≤n:=by exact_mod_cast hn16
  have hn0:0<(n:ℝ):=by linarith
  have hln:0≤Real.log (n:ℝ):=Real.log_nonneg (by linarith)
  have hln2:Real.log 2≤Real.log (n:ℝ):=Real.log_le_log (by norm_num) (by linarith)
  rw [Real.norm_of_nonneg hln,Real.norm_of_nonneg (Real.rpow_nonneg hn0.le _)] at hn
  rw [Real.log_mul (by norm_num) (pow_ne_zero _ hn0.ne'),Real.log_pow]
  linarith

#print axioms eventual_log_column_scale
end Erdos287

namespace Erdos287
/-- A conservative polynomial column scale is adequate even after
retaining only half the prime pool. This uses no new asymptotic
distribution hypothesis beyond the already proved density. -/
theorem eventual_protected_fourier_slack:
    ∀ᶠ n:ℕ in atTop,∀ Q:ℕ,2*n^5≤Q→Real.log (2*(Q:ℝ))≤n→
      Real.log ((2*n^5+2)*Q:ℕ)<(((2*n:ℕ):ℝ)+1)*Real.log (n^5:ℕ) ∧
      2*Real.log (2*(Q:ℝ))≤((n^5:ℕ):ℝ)/(10*Real.log (2*((n^5:ℕ):ℝ))) ∧
      28*((2*n:ℕ):ℝ)<((n^5:ℕ):ℝ)/(10*Real.log (2*((n^5:ℕ):ℝ))) ∧
      128*((2*n:ℕ):ℝ)^2*(2*((n^5:ℕ):ℝ))^2*Real.log (2*(Q:ℝ))<
         (((n^5:ℕ):ℝ)/(10*Real.log (2*((n^5:ℕ):ℝ))))^3 := by
  filter_upwards [eventual_log_column_scale,eventually_ge_atTop (10000000:ℕ)] with n hn hN
  intro Q hQ hlog
  have hnR:(10000000:ℝ)≤n:=by exact_mod_cast hN
  have hn0:0<(n:ℝ):=by linarith
  have hQ0:0<Q:=(show 0<2*n^5 by positivity).trans_le hQ
  have hlogW:0<Real.log (2*(n:ℝ)^5):=by
    apply Real.log_pos
    have hh:1≤(n:ℝ)^5:=one_le_pow₀ (by linarith)
    linarith
  have hlogW1:1<Real.log ((n:ℝ)^5):=by
    have h:Real.log 2≤Real.log (n:ℝ):=Real.log_le_log (by norm_num) (by linarith)
    have h2:(1/2:ℝ)≤Real.log 2:=by
      have hh:=Real.log_le_sub_one_of_pos (show (0:ℝ)<1/2 by norm_num)
      rw [Real.log_div (by norm_num) (by norm_num),Real.log_one] at hh
      linarith
    rw [Real.log_pow]
    norm_num
    linarith
  have hL:Real.log ((2*(n:ℝ)^5+2)*(Q:ℝ))< (2*(n:ℝ)+1)*Real.log ((n:ℝ)^5):=by
    rw [Real.log_mul (by positivity) (by exact_mod_cast hQ0.ne')]
    have h1:Real.log (2*(n:ℝ)^5+2)≤Real.log (4*(n:ℝ)^5):=by
      apply Real.log_le_log (by positivity)
      have hh:1≤(n:ℝ)^5:=one_le_pow₀ (by linarith)
      linarith
    rw [Real.log_mul (by norm_num) (by positivity)] at h1
    have h4:Real.log 4≤2:=by
      have hh:=Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)
      rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]
      norm_num
      linarith
    have hQlog:Real.log (Q:ℝ)≤n:=by
      rw [Real.log_mul (by norm_num) (by exact_mod_cast hQ0.ne')] at hlog
      linarith [Real.log_pos (by norm_num:1<(2:ℝ))]
    have hprod:=mul_lt_mul_of_pos_left hlogW1 (show (0:ℝ)<2*n by positivity)
    linarith
  have hWn:(n:ℝ)^(1/4:ℝ)≤n:=by
    simpa using Real.rpow_le_rpow_of_exponent_le (show (1:ℝ)≤n by linarith) (show (1/4:ℝ)≤1 by norm_num)
  have hden:56*(n:ℝ)<(n:ℝ)^5/(10*Real.log (2*(n:ℝ)^5)):=by
    apply (lt_div_iff₀ (by positivity)).mpr
    have hm:=mul_le_mul_of_nonneg_left (hn.trans hWn) (show (0:ℝ)≤560*n by positivity)
    have hh:560*(n:ℝ)^2<(n:ℝ)^5:=by
      have h1:560<(n:ℝ)^3:=by
        have h2: (n:ℝ)≤(n:ℝ)^3:=by simpa using pow_le_pow_right₀ (show (1:ℝ)≤n by linarith) (show 1≤3 by decide)
        linarith
      have hh:=mul_lt_mul_of_pos_right h1 (show (0:ℝ)<(n:ℝ)^2 by positivity)
      calc
        _<(n:ℝ)^3*(n:ℝ)^2:=hh
        _=_:=by ring
    nlinarith
  have hcube:128*(2*(n:ℝ))^2*(2*(n:ℝ)^5)^2*Real.log (2*(Q:ℝ))<
      ((n:ℝ)^5/(10*Real.log (2*(n:ℝ)^5)))^3:=by
    have hlogcube:Real.log (2*(n:ℝ)^5)^3≤(n:ℝ):=by
      have hh:=pow_le_pow_left₀ hlogW.le hn 3
      have he:((n:ℝ)^(1/4:ℝ))^3=(n:ℝ)^(3/4:ℝ):=by
        rw [←Real.rpow_natCast,←Real.rpow_mul hn0.le];norm_num
      rw [he] at hh
      exact hh.trans (by simpa using Real.rpow_le_rpow_of_exponent_le (show (1:ℝ)≤n by linarith) (show (3/4:ℝ)≤1 by norm_num))
    have hbound:128*(2*(n:ℝ))^2*(2*(n:ℝ)^5)^2*Real.log (2*(Q:ℝ))≤2048*(n:ℝ)^13:=by
      calc
        _≤128*(2*(n:ℝ))^2*(2*(n:ℝ)^5)^2*n:=mul_le_mul_of_nonneg_left hlog (by positivity)
        _=_:=by ring
    have hfactor:(10*Real.log (2*(n:ℝ)^5))^3≤1000*(n:ℝ):=by
      rw [mul_pow]
      norm_num
      exact hlogcube
    rw [div_pow]
    apply (lt_div_iff₀ (by positivity)).mpr
    calc
      _≤(2048*(n:ℝ)^13)*(1000*(n:ℝ)):=mul_le_mul hbound hfactor (by positivity) (by positivity)
      _=2048000*(n:ℝ)^14:=by ring
      _<(n:ℝ)*(n:ℝ)^14:=mul_lt_mul_of_pos_right (by linarith) (by positivity)
      _=((n:ℝ)^5)^3:=by ring
  push_cast
  exact ⟨hL,by linarith,by linarith,hcube⟩

#print axioms eventual_protected_fourier_slack
end Erdos287

namespace Erdos287
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
/-- The newly constructed protected columns can now realize every
reciprocal residue in the actual prime-power row under the explicit
scale assumptions, rather than requiring a Fourier slack hypothesis. -/
theorem eventual_protected_prime_residue_pool
    (R L a C Cphys:ℕ) (hR:2≤R) (hC:0<C) (hphys:0<Cphys) :
    ∃ ρ:ℚ,0<ρ ∧ ∃ D:ℕ,0<D ∧
    ∀ (M p e U V K W nlog:ℕ→ℕ),
    Tendsto M atTop atTop → Tendsto V atTop atTop → Tendsto W atTop atTop → Tendsto nlog atTop atTop →
    (∀ n,(p n).Prime ∧ p n≠2 ∧ 0<e n) →
    (∀ n,0<W n) →
    (∀ n,M n≤Cphys*(p n^e n*W n)*(V n-U n+1)) →
    (∀ᶠ n in atTop,K n≤L*(Nat.log 2 (M n))^a) →
    (∀ᶠ n in atTop,(Nat.log 2 (M n))^(a+2+8*(162*D*(a+3)+32))≤V n-U n+1) →
    (∀ᶠ n in atTop,0<U n ∧ U n<V n ∧ V n≤C*(V n-U n)) →
    (∀ᶠ n in atTop,W n=(nlog n)^5 ∧ 2*W n≤p n^e n ∧ Real.log (2*((p n^e n:ℕ):ℝ))≤nlog n) →
    ∀ᶠ n in atTop,∃ Y:ℕ,Y^R≤2^(R*(4*R*R))*V n ∧
      ∀ ε:ℕ, ε<2→∃ s:ℕ,∃ J:Finset ℕ,
        U n≤s∧s≤V n∧s%2=ε∧s.Coprime (p n)∧boundedPrimePowers s Y∧
        (W n:ℝ)/(10*Real.log (2*(W n:ℝ)))≤(J.card:ℝ) ∧
        (∀ q∈J,q.Prime∧q≠2∧q≠p n∧W n<q∧q≤2*W n∧
          ∀ m j r:ℕ,∀ σ:ℤ,1≤m → m≤K n → 0<j → r.Prime → r^j≤M n → (σ=1∨σ= -1) →
            ((p n^e n*q:ℕ):ℤ)*s+σ ≠ m*(r:ℤ)^j) ∧
        ∀ r:ZMod (p n^e n),∃ S⊆J,(∑ q∈S,(q:ZMod (p n^e n))⁻¹)=r := by
  obtain ⟨ρ,hρ,D,hD,h⟩:=eventual_actual_prime_column_supply R L a C Cphys hR hC hphys
  refine ⟨ρ,hρ,D,hD,?_⟩
  intro M p e U V K W nlog hM hV hWtop hlogtop hp hW hscale hK hT hUV hgeom
  have hh:=h M p e U V K W hM hV hWtop hp hW hscale hK hT hUV
  filter_upwards [hh,hgeom,hlogtop.eventually eventual_protected_fourier_slack,hWtop.eventually (eventually_ge_atTop (2:ℕ))] with n hn hg hslack hw2
  obtain ⟨Y,hY,hcount⟩:=hn
  obtain ⟨hw,hQ,hlog⟩:=hg
  obtain ⟨hR,hN,hN2,hN3⟩:=hslack (p n^e n) (by rwa [←hw]) hlog
  rw [←hw] at hR hN hN2 hN3
  refine ⟨Y,hY,?_⟩
  intro ε hε
  obtain ⟨s,J,hsU,hsV,hpar,hcop,hpow,hden,hJ⟩:=hcount ε hε
  refine ⟨s,J,hsU,hsV,hpar,hcop,hpow,hden,hJ,?_⟩
  let :NeZero (p n^e n):=⟨pow_ne_zero _ (hp n).1.ne_zero⟩
  have hj':∀ j∈J,j.Prime∧W n<j∧j≤2*W n∧j.Coprime (p n^e n):=by
    intro j hj
    obtain ⟨hjP,hj2,hjne,hjlo,hjhi,_⟩:=hJ j hj
    exact ⟨hjP,hjlo,hjhi,((Nat.coprime_primes hjP (hp n).1).mpr hjne).pow_right _⟩
  apply protected_prime_target_from_density (p n^e n) (W n) (2*nlog n) J (by omega) hQ hj' hR hden hN
  · exact_mod_cast hN2
  · simpa only [Nat.cast_mul,Nat.cast_ofNat] using hN3

#print axioms eventual_protected_prime_residue_pool
end Erdos287
