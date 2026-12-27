import SmoothCoreSmallGrid
open Filter Asymptotics
open scoped BigOperators Topology
namespace Erdos287

/-- Explicit quantitative core entropy estimate in terms of a
shorter LCM and the square-root correction. -/
theorem smooth_core_entropy_log_bound (n Y:ℕ) (hn:0<n) (hY:Y≤n) :
    Real.log ((subsetValues (smoothSites n Y) (fun i=>(1:ℚ)/i)).card:ℝ)≤
      Real.log (Nat.lcmUpto Y:ℝ)+(n.sqrt:ℝ)*Real.log n+Real.log ((n:ℝ)+1) := by
  let U:=smoothSites n Y
  let D:=U.lcm id
  have hU:U⊆Finset.Icc 1 n:=Finset.filter_subset _ _
  have hpos:∀ i∈U,0 < i :=fun i hi=> (Finset.mem_Icc.mp (hU hi)).1
  have hD:0<D:=by
    apply Nat.pos_of_ne_zero
    simp only [D,ne_eq,Finset.lcm_eq_zero_iff]
    push_neg
    exact fun i hi=>(hpos i hi).ne'
  have hc:U.card≤n:=by
    simpa using Finset.card_le_card hU
  have h1:=grid_entropy_log_upper U D n hD (fun i hi=>⟨hpos i hi,Finset.dvd_lcm (f:=id) hi⟩) hc
  have h2: (D:ℝ)≤(Nat.lcmUpto Y:ℝ)*(n:ℝ)^n.sqrt:=by
    exact_mod_cast smooth_core_grid_bound n Y hn hY
  have h3:=Real.log_le_log (by exact_mod_cast hD) h2
  rw [Real.log_mul (by exact_mod_cast Nat.lcmUpto_ne_zero Y) (pow_ne_zero _ (by exact_mod_cast hn.ne')),Real.log_pow] at h3
  linarith

/-- Core entropy is O(n/log n) for the marker threshold 4n/log n.
The bound uses a single short LCM, not an assumption about the
distribution of smooth denominators. -/
theorem eventually_smooth_core_entropy :
    ∃ N:ℕ,∀ n≥N,∀ Y≤n, (Y:ℝ)≤4*(n:ℝ)/Real.log n →
      Real.log ((subsetValues (smoothSites n Y) (fun i=>(1:ℚ)/i)).card:ℝ)≤
        11*(n:ℝ)/Real.log n := by
  obtain ⟨B,hB⟩:=eventually_lcm_log_two
  have hsmall:∀ᶠ x:ℝ in atTop, (Real.log x)^2≤Real.sqrt x := by
    have h:= (isLittleO_log_rpow_rpow_atTop (2:ℝ) (by norm_num : (0:ℝ)<1/2)).bound (by norm_num : (0:ℝ)<1)
    filter_upwards [h,eventually_gt_atTop (1:ℝ)] with x hx hx1
    rw [one_mul,Real.norm_of_nonneg (Real.rpow_nonneg (Real.log_nonneg hx1.le) _),Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _),←Real.sqrt_eq_rpow] at hx
    simpa using hx
  have hsmallN:=tendsto_natCast_atTop_atTop.eventually hsmall
  have hBN : ∀ᶠ n:ℕ in atTop,(B:ℝ)≤(n:ℝ)/Real.log n := by
    have hs:= (Real.isLittleO_log_id_atTop.const_mul_left (B:ℝ)).bound (by norm_num : (0:ℝ)<1)
    have hsN:=tendsto_natCast_atTop_atTop.eventually hs
    filter_upwards [hsN,eventually_gt_atTop (1:ℕ)] with n h hn
    have hh:(1:ℝ)<n:=by exact_mod_cast hn
    have hl:=Real.log_pos hh
    change ‖(B:ℝ)*Real.log n‖≤1*‖(n:ℝ)‖ at h
    rw [one_mul,Real.norm_of_nonneg (mul_nonneg (by positivity) hl.le),Real.norm_of_nonneg (by positivity)] at h
    exact (le_div_iff₀ hl).2 h
  have hall:∀ᶠ n:ℕ in atTop, (Real.log (n:ℝ))^2≤Real.sqrt n ∧
    (B:ℝ)≤(n:ℝ)/Real.log n ∧ 2≤n := by
    filter_upwards [hsmallN,hBN,eventually_ge_atTop (2:ℕ)] with n h1 h2 h3
    exact ⟨h1,h2,h3⟩
  rw [eventually_atTop] at hall
  obtain ⟨N,hN⟩:=hall
  refine ⟨N,?_⟩
  intro n hn Y hY hYlog
  obtain ⟨hsmall,hBlarge,hn2⟩:=hN n hn
  have hn0:0<n:=by omega
  have hx:(1:ℝ)<n:=by exact_mod_cast (show 1<n by omega)
  have hln:0<Real.log (n:ℝ):=Real.log_pos hx
  let j:=max B Y
  have hj:B≤j:=le_max_left _ _
  have hYj:Y≤j:=le_max_right _ _
  have hjR:(j:ℝ)≤4*(n:ℝ)/Real.log n:=by
    dsimp [j]; rw [Nat.cast_max]
    have hh:(n:ℝ)/Real.log n≤4*(n:ℝ)/Real.log n:=by rw [mul_div_assoc]; nlinarith [show 0≤(n:ℝ)/Real.log n by positivity]
    exact max_le (hBlarge.trans hh) hYlog
  have hdiv:Nat.lcmUpto Y∣Nat.lcmUpto j:=by
    apply Finset.lcm_dvd
    intro d hd
    exact Finset.dvd_lcm (f:=id) (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hd).1,(Finset.mem_Icc.mp hd).2.trans hYj⟩)
  have hL:Real.log (Nat.lcmUpto Y:ℝ)≤8*(n:ℝ)/Real.log n := by
    have hY0:(0:ℝ)<Nat.lcmUpto Y:=by exact_mod_cast Nat.lcmUpto_pos Y
    have hYjR:(Nat.lcmUpto Y:ℝ)≤Nat.lcmUpto j:=by exact_mod_cast Nat.le_of_dvd (Nat.lcmUpto_pos j) hdiv
    have hh:Real.log (Nat.lcmUpto Y:ℝ)≤2*(j:ℝ):=(Real.log_le_log hY0 hYjR).trans (hB j hj)
    rw [mul_div_assoc] at hjR ⊢
    linarith
  have hsq:(n.sqrt:ℝ)≤Real.sqrt n:=Real.le_sqrt_of_sq_le (by exact_mod_cast Nat.sqrt_le' n)
  have hsqR:Real.sqrt (n:ℝ)^2=n:=Real.sq_sqrt (by positivity)
  have hcorr:(n.sqrt:ℝ)*Real.log n≤(n:ℝ)/Real.log n:=by
    apply (le_div_iff₀ hln).2
    nlinarith [mul_le_mul_of_nonneg_right hsq (sq_nonneg (Real.log (n:ℝ))),
      mul_le_mul_of_nonneg_left hsmall (Real.sqrt_nonneg (n:ℝ))]
  have hlogn1:Real.log ((n:ℝ)+1)≤2*Real.log n:=by
    rw [←show Real.log ((n:ℝ)^2)=2*Real.log n by rw [Real.log_pow];norm_num]
    apply Real.log_le_log (by positivity)
    have hn2R:(2:ℝ)≤n:=by exact_mod_cast hn2
    nlinarith [mul_nonneg (show 0≤(n:ℝ)-2 by linarith) (show 0≤(n:ℝ) by positivity)]
  have hlogextra:Real.log ((n:ℝ)+1)≤2*(n:ℝ)/Real.log n:=by
    apply (le_div_iff₀ hln).2
    have hr:Real.sqrt (n:ℝ)≤n:=Real.sqrt_le_self_iff.mpr (Or.inr hx.le)
    nlinarith [mul_le_mul_of_nonneg_right hlogn1 hln.le]
  rw [mul_div_assoc] at hL hlogextra ⊢
  linarith [smooth_core_entropy_log_bound n Y hn0 hY]
#print axioms smooth_core_entropy_log_bound
#print axioms eventually_smooth_core_entropy
end Erdos287
