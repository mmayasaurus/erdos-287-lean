import PrimeDyadicReciprocalMass
open Filter Asymptotics
open scoped Topology BigOperators
namespace Erdos287
theorem eventual_prime_count_upper:
    ∀ᶠ H:ℕ in atTop,(Nat.primeCounting H:ℝ)≤2*(H:ℝ)/Real.log H := by
  have hpos:∀ᶠ x:ℝ in atTop,(x/Real.log x)≠0:=by
    filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
    exact ne_of_gt (div_pos (by linarith) (Real.log_pos hx))
  have hlim:Tendsto (fun x:ℝ=>(Nat.primeCounting ⌊x⌋₊:ℝ)/(x/Real.log x)) atTop (𝓝 1):=
    (isEquivalent_iff_tendsto_one hpos).mp Nat.isEquivalent_primeCounting
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (hlim.eventually (gt_mem_nhds (show (1:ℝ)<2 by norm_num))),eventually_ge_atTop (2:ℕ)] with H hh hH
  rw [Nat.floor_natCast] at hh
  have hlog:0<Real.log (H:ℝ):=Real.log_pos (by exact_mod_cast (show 1<H by omega))
  have h:= (div_lt_iff₀ (show 0<(H:ℝ)/Real.log H by positivity)).mp hh
  linarith [show 2*((H:ℝ)/Real.log H)=2*(H:ℝ)/Real.log H by ring]
/-- Each dyadic prime shell at exponent e contributes at most
8/e reciprocal prime mass once the prime counting upper bound holds. -/
theorem dyadic_prime_reciprocal_upper (N e:ℕ) (he:0<e) (hN:N≤2^(e+1))
    (hπ:∀ H≥N,(Nat.primeCounting H:ℝ)≤2*(H:ℝ)/Real.log H):
    ∑ p∈halfPrimePool (2^(e+1)),(1:ℝ)/p≤8/(e:ℝ) := by
  let J:=halfPrimePool (2^(e+1))
  have hpow:0<(2:ℝ)^e:=by positivity
  have hlow:∀ p∈J,2^e<p:=by
    intro p hp
    obtain ⟨h1,h2⟩:=Finset.mem_sdiff.mp hp
    have hpr:=(Nat.mem_primesLE.mp h1).2
    by_contra! hh
    exact h2 (Nat.mem_primesLE.mpr ⟨by simpa [pow_succ] using hh,hpr⟩)
  have hc:J.card≤Nat.primeCounting (2^(e+1)):=by
    rw [←Nat.primesLE_card_eq_primeCounting]
    exact Finset.card_le_card Finset.sdiff_subset
  have hcR:(J.card:ℝ)≤2*((2:ℝ)^(e+1))/Real.log ((2:ℝ)^(e+1)):=by
    have hh:=hπ (2^(e+1)) hN
    push_cast at hh
    exact (by exact_mod_cast hc : (J.card:ℝ)≤Nat.primeCounting (2^(e+1))).trans hh
  have hs:∑ p∈J,(1:ℝ)/p≤∑ p∈J,1/(2:ℝ)^e:=by
    apply Finset.sum_le_sum
    intro p hp
    exact one_div_le_one_div_of_le hpow (by exact_mod_cast (hlow p hp).le)
  rw [Finset.sum_const,nsmul_eq_mul] at hs
  refine hs.trans ((mul_le_mul_of_nonneg_right hcR (by positivity)).trans ?_)
  have hlog2:(1/2:ℝ)≤Real.log 2:=by
    have h:=Real.log_le_sub_one_of_pos (show (0:ℝ)<1/2 by norm_num)
    rw [Real.log_div (by norm_num) (by norm_num),Real.log_one] at h
    linarith
  have heR:0<(e:ℝ):=by exact_mod_cast he
  have hh:0<Real.log ((2:ℝ)^(e+1)):=by rw [Real.log_pow];positivity
  have heq:2*((2:ℝ)^(e+1))/Real.log ((2:ℝ)^(e+1))*(1/(2:ℝ)^e)=4/Real.log ((2:ℝ)^(e+1)):=by rw [pow_succ];field_simp <;> ring
  rw [heq]
  apply (div_le_div_iff₀ hh heR).2
  rw [Real.log_pow,Nat.cast_add,Nat.cast_one]
  nlinarith [mul_le_mul_of_nonneg_left hlog2 (show 0≤(e:ℝ)+1 by positivity)]
#print axioms eventual_prime_count_upper
#print axioms dyadic_prime_reciprocal_upper
end Erdos287
