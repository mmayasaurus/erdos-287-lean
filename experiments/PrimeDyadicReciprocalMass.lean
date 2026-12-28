import PrimeIntervalPool
import Mathlib.NumberTheory.LSeries.WeakPNT
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Choose.Bounds
open Filter Asymptotics
open scoped Topology
namespace Erdos287

/-- A dyadic half interval has at least H/(5 log H) primes eventually. -/
theorem eventually_prime_half_interval_log_count :
    ∀ᶠ H:ℕ in atTop,
      (1/5:ℝ)*((H:ℝ)/Real.log H) ≤ ((Nat.primeCounting H:ℝ)-(Nat.primeCounting (H/2):ℝ)) := by
  have hpos:∀ᶠ x:ℝ in atTop,(x/Real.log x)≠0:=by
    filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
    exact ne_of_gt (div_pos (by linarith) (Real.log_pos hx))
  have hlim:Tendsto (fun x:ℝ=>(Nat.primeCounting ⌊x⌋₊:ℝ)/(x/Real.log x)) atTop (𝓝 1):=
    (isEquivalent_iff_tendsto_one hpos).mp Nat.isEquivalent_primeCounting
  have hlo:=hlim.eventually (lt_mem_nhds (show (9/10:ℝ)<1 by norm_num))
  have hhi:=hlim.eventually (gt_mem_nhds (show (1:ℝ)<11/10 by norm_num))
  have htop1:Tendsto (fun H:ℕ=>(H:ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop
  have htop2:Tendsto (fun H:ℕ=>(H:ℝ)/2) atTop atTop:=htop1.atTop_div_const (by norm_num)
  have hlog:∀ᶠ x:ℝ in atTop, ‖Real.log x‖≤(1/10:ℝ)*‖x^(1/2:ℝ)‖:=
    (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/2)).bound (by norm_num)
  filter_upwards [htop1.eventually hlo,htop2.eventually hhi,htop1.eventually hlog,
    eventually_gt_atTop (32:ℕ)] with H h1 h2 h3 hH
  have hHr:(32:ℝ)<H:=by exact_mod_cast hH
  have hposH:(0:ℝ)<H:=by positivity
  have hl:0<Real.log (H:ℝ):=Real.log_pos (by linarith)
  have hl2:0<Real.log ((H:ℝ)/2):=Real.log_pos (by linarith)
  rw [Nat.floor_natCast] at h1
  have hfloor:⌊(H:ℝ)/2⌋₊=H/2:=by
    change ⌊(H:ℝ)/(2:ℕ)⌋₊=H/2
    rw [Nat.floor_div_natCast]
    simp
  rw [hfloor] at h2
  have hlo' : (9/10:ℝ)*((H:ℝ)/Real.log H)<Nat.primeCounting H:=
    (lt_div_iff₀ (by positivity)).mp h1
  have hhi' : (Nat.primeCounting (H/2):ℝ)<(11/10:ℝ)*(((H:ℝ)/2)/Real.log ((H:ℝ)/2)):=
    (div_lt_iff₀ (by positivity)).mp h2
  have hlogratio: (4/5:ℝ)*Real.log H≤Real.log ((H:ℝ)/2):=by
    rw [Real.log_div (by positivity) (by norm_num)]
    have hlog32: Real.log 32 < Real.log (H:ℝ):=Real.log_lt_log (by norm_num) hHr
    rw [show (32:ℝ)=2^5 by norm_num,Real.log_pow] at hlog32
    norm_num at hlog32
    linarith
  have hu : (11/10:ℝ)*(((H:ℝ)/2)/Real.log ((H:ℝ)/2))≤(7/10:ℝ)*((H:ℝ)/Real.log H):=by
    rw [←mul_div_assoc]
    rw [←mul_div_assoc (7/10:ℝ) (H:ℝ) (Real.log H)]
    apply (div_le_div_iff₀ hl2 hl).mpr
    nlinarith [mul_le_mul_of_nonneg_left hlogratio hposH.le]
  linarith
#print axioms eventually_prime_half_interval_log_count
end Erdos287

namespace Erdos287
theorem eventually_half_pool_reciprocal_mass :
    ∀ᶠ H:ℕ in atTop, 1/(5*Real.log (H:ℝ)) ≤ ∑ p∈halfPrimePool H, (1:ℝ)/p := by
  filter_upwards [eventually_prime_half_interval_log_count, eventually_gt_atTop (2:ℕ)] with H h hH
  have hH0:0<(H:ℝ):= by exact_mod_cast (show 0<H by omega)
  have hlog:0<Real.log (H:ℝ):=Real.log_pos (by exact_mod_cast (show 1<H by omega))
  have hc:(1/5:ℝ)*((H:ℝ)/Real.log H)≤((halfPrimePool H).card:ℝ):=by
    rw [halfPrimePool_card,Nat.cast_sub]
    · exact h
    · exact Nat.monotone_primeCounting (Nat.div_le_self _ _)
  have hf:∑ p∈halfPrimePool H,(1:ℝ)/H ≤∑ p∈halfPrimePool H,(1:ℝ)/p:=by
    apply Finset.sum_le_sum
    intro p hp
    have hpp:=halfPrimePool_prime H p hp
    have hl:p≤H:=(Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hp).1).1
    exact one_div_le_one_div_of_le (by exact_mod_cast hpp.pos) (by exact_mod_cast hl)
  have ht:1/(5*Real.log (H:ℝ))≤((halfPrimePool H).card:ℝ)*(1/(H:ℝ)):=by
    have hh:=mul_le_mul_of_nonneg_right hc (show 0≤1/(H:ℝ) by positivity)
    convert hh using 1
    field_simp
  exact ht.trans (by simpa using hf)

#print axioms eventually_half_pool_reciprocal_mass
end Erdos287

namespace Erdos287
/-- Summing disjoint dyadic shells avoids the vanishing 1/log X
density of a single shell. The lower bound is uniform in the scale
when the number of occupied shells is proportional to the log scale. -/
theorem dyadic_band_reciprocal_mass (lo hi B:ℕ)
    (hlo:1≤lo) (hlh:lo≤hi) (hB:B≤2^lo)
    (hbase:∀ H≥B, 1/(5*Real.log (H:ℝ)) ≤ ∑ p∈halfPrimePool H,(1:ℝ)/p) :
    ((hi-lo+1:ℕ):ℝ)/(5*(hi:ℝ)*Real.log 2) ≤
      ∑ p∈(Finset.Icc lo hi).biUnion (fun k=>halfPrimePool (2^k)),(1:ℝ)/p := by
  classical
  have hhi:0<(hi:ℝ):=by exact_mod_cast (show 0<hi by omega)
  have hlog:0<Real.log 2:=Real.log_pos (by norm_num)
  rw [Finset.sum_biUnion]
  · have hb:∀ k∈Finset.Icc lo hi, 1/(5*(hi:ℝ)*Real.log 2)≤
          ∑ p∈halfPrimePool (2^k),(1:ℝ)/p:=by
      intro k hk
      obtain ⟨hkl,hku⟩:=Finset.mem_Icc.mp hk
      have hk0:0<(k:ℝ):=by exact_mod_cast (show 0<k by omega)
      have hh:=hbase (2^k) (hB.trans (Nat.pow_le_pow_right (by decide) hkl))
      push_cast at hh
      rw [Real.log_pow] at hh
      refine le_trans ?_ hh
      apply one_div_le_one_div_of_le (by positivity)
      have hkuR:(k:ℝ)≤hi:=by exact_mod_cast hku
      nlinarith
    have hsum:=Finset.sum_le_sum hb
    rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc] at hsum
    rw [show hi+1-lo=hi-lo+1 by omega] at hsum
    simpa [div_eq_mul_inv] using hsum
  · intro a ha b hb hab
    apply Finset.disjoint_left.mpr
    intro p hp hq
    have upper : ∀ j:ℕ, p∈halfPrimePool (2^j)→p≤2^j:=by
      intro j hj
      exact (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hj).1).1
    have lower : ∀ j:ℕ,1≤j→p∈halfPrimePool (2^j)→2^(j-1)<p:=by
      intro j hj hmem
      obtain ⟨h1,h2⟩:=Finset.mem_sdiff.mp hmem
      have hP:=Nat.mem_primesLE.mp h1
      have he:2^j/2=2^(j-1):=by
        calc
          2^j/2=2^(j-1+1)/2:=by congr 2 <;> omega
          _=2^(j-1):=by rw [pow_succ,Nat.mul_div_cancel _ (by decide:0<2)]
      by_contra! hle
      exact h2 (Nat.mem_primesLE.mpr ⟨by simpa [he] using hle,hP.2⟩)
    have ha1:1≤a:=hlo.trans (Finset.mem_Icc.mp ha).1
    have hb1:1≤b:=hlo.trans (Finset.mem_Icc.mp hb).1
    rcases lt_or_gt_of_ne hab with h|h
    · have hpow:2^a≤2^(b-1):=Nat.pow_le_pow_right (by decide) (by omega)
      exact (not_lt_of_ge ((upper a hp).trans hpow)) (lower b hb1 hq)
    · have hpow:2^b≤2^(a-1):=Nat.pow_le_pow_right (by decide) (by omega)
      exact (not_lt_of_ge ((upper b hq).trans hpow)) (lower a ha1 hp)

#print axioms dyadic_band_reciprocal_mass
end Erdos287

namespace Erdos287
/-- A fixed-width power band has a uniform positive reciprocal
prime mass, not merely a density tending to zero. -/
theorem eventual_power_band_reciprocal_mass (a b:ℕ) (ha:1≤a) (hab:a<b) :
    ∀ᶠ n:ℕ in atTop,
    ((b-a:ℕ):ℝ)/(5*(b:ℝ)*Real.log 2) ≤
    ∑ p∈(Finset.Icc (a*n) (b*n)).biUnion (fun k=>halfPrimePool (2^k)),(1:ℝ)/p := by
  have h:=eventually_half_pool_reciprocal_mass
  rw [eventually_atTop] at h
  obtain ⟨B,hB⟩:=h
  filter_upwards [eventually_ge_atTop (max B 1)] with n hn
  have hn1:1≤n:=le_trans (le_max_right _ _) hn
  have hBn:B≤n:=le_trans (le_max_left _ _) hn
  have hna:n≤a*n:=by nlinarith
  have hpow:a*n≤2^(a*n):=by
    generalize a*n=m
    induction m with
    | zero=>simp
    | succ m ih=>
      rw [pow_succ]
      have hp:0<2^m:=by positivity
      omega
  have hh:=dyadic_band_reciprocal_mass (a*n) (b*n) B (by nlinarith)
    (Nat.mul_le_mul_right _ hab.le) (hBn.trans (hna.trans hpow)) hB
  refine le_trans ?_ hh
  have hnR:0<(n:ℝ):=by exact_mod_cast (show 0<n by omega)
  have hbR:0<(b:ℝ):=by exact_mod_cast (show 0<b by omega)
  have hl:0<Real.log 2:=Real.log_pos (by norm_num)
  have he:b*n-a*n=(b-a)*n:=by rw [Nat.sub_mul]
  rw [he,Nat.cast_add,Nat.cast_mul,Nat.cast_mul]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  push_cast
  nlinarith [mul_nonneg hbR.le hl.le]

#print axioms eventual_power_band_reciprocal_mass
end Erdos287
