import TerminalParityAsymptotic
open Filter Asymptotics
open scoped Topology
namespace Erdos287

/-- A dyadic half interval contains at least H/(5 log H) primes at
large scales, retaining the quantitative estimate from PNT. -/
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

open Classical
namespace Erdos287
/-- For every sufficiently large H, uniformly in all widths L
meeting the explicit cofactor budget, the number of extra omissions
of each parity is at least M/(40 log M), where M=8LH. -/
theorem eventually_terminal_parity_log_count :
    ∃ H₀:ℕ,∀ H≥H₀,∀ L K a:ℕ,
      0<L→0<K→a≤3*L*H→16*L≤H/2→K≤H/2→poleBudget (16*L)≤H/2→
      ∀ S:Finset ℕ,(∀ n∈S,0<n∧n≤8*L*H)→(gridMass S).den∣K→
      ∀ b<2,
      ((8*L*H:ℕ):ℝ)/(40*Real.log ((8*L*H:ℕ):ℝ)) ≤
        (((Finset.Icc a (8*L*H)).filter (fun n=>n∉S∧¬highPoleSite (2*H) n∧n%2=b)).card:ℝ):=by
  obtain ⟨B,hB⟩:=eventually_atTop.mp eventually_prime_half_interval_log_count
  refine ⟨max B 2,?_⟩
  intro H hH L K a hL hK ha hHsize hKsize hbudget S hS hg b hb
  have h2:2≤H:=(le_max_right _ _).trans hH
  have hpr:=hB H ((le_max_left _ _).trans hH)
  have hcount:(1/5:ℝ)*((H:ℝ)/Real.log H)≤((halfPrimePool H).card:ℝ):=by
    rw [halfPrimePool_card,Nat.cast_sub]
    · exact hpr
    · exact Nat.monotone_primeCounting (Nat.div_le_self _ _)
  have hc:=terminal_parity_band S a H L K hL hK ha hHsize hKsize hbudget hS hg b hb
  have hcast:((halfPrimePool H).card:ℝ)*L≤
      (((Finset.Icc a (8*L*H)).filter (fun n=>n∉S∧¬highPoleSite (2*H) n∧n%2=b)).card:ℝ):=by exact_mod_cast hc
  have hLr:(1:ℝ)≤L:=by exact_mod_cast hL
  have hHr:(2:ℝ)≤H:=by exact_mod_cast h2
  have hlog:0<Real.log (H:ℝ):=Real.log_pos (by linarith)
  have hm:(H:ℝ)≤8*(L:ℝ)*H:=by nlinarith
  have hlogM:Real.log (H:ℝ)≤Real.log (8*(L:ℝ)*H):=Real.log_le_log (by positivity) hm
  have hlogMpos:0<Real.log (8*(L:ℝ)*H):=hlog.trans_le hlogM
  have hratio:(8*(L:ℝ)*H)/(40*Real.log (8*(L:ℝ)*H))≤(1/5:ℝ)*((H:ℝ)/Real.log H)*L:=by
    have hh:(8*(L:ℝ)*H)/(40*Real.log (8*(L:ℝ)*H))≤(8*(L:ℝ)*H)/(40*Real.log H):=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    convert hh using 1 <;> ring
  push_cast
  exact hratio.trans ((mul_le_mul_of_nonneg_right hcount (by positivity)).trans hcast)
#print axioms eventually_terminal_parity_log_count
end Erdos287
