import CompactPengKernelFullLower
import CompactPengKernelRatioNumerical
import CompactPengKernelRatioTransfer
import Mathlib.Tactic
open MeasureTheory Set
open scoped BigOperators Interval ENNReal
namespace Erdos287.CompactPole
noncomputable def fullMoment (m r n:ℕ) (u:ℝ→ℝ) (h δ:ℝ) : ℝ :=
  ∫ x, (Set.univ.pi (fun _:Fin m=>Ioi (1:ℝ))).indicator
    (fun x=>(fullMarginal m r n u h δ x)^2*(∏ i:Fin m,(x i)^(-2:ℤ))) x

noncomputable def rectMoment (m r n:ℕ) : ℝ :=
  (Real.log (n+1:ℝ))^(2*r)*(1-(n+1:ℝ)⁻¹)^m

theorem full_moment_lower (m r n:ℕ) (u:ℝ→ℝ) (δ:ℝ)
    (hn:0<n) (hr:r≤2) (hm:m+r≤n+1) (hd:0<δ)
    (hlog:800<Real.log (n+1:ℝ))
    (hu:Antitone u) (h0:∀ t,0≤u t) (h1:∀ t,u t≤1)
    (hu0:∀ t≤0,u t=1) (hu1:∀ t≥1,u t=0) :
    (1-39204/(Real.log (n+1:ℝ))^2)*rectMoment m r n ≤
      fullMoment m r n u ((99/100)*δ/((n+1:ℝ)*Real.log (n+1:ℝ))) δ := by
  unfold rectMoment fullMoment
  rw [←mul_assoc]
  exact (kernel_marginal_lower_actual m r n u δ hn hr hm hd hlog hu h0 h1 hu0 hu1).trans
    (full_kernel_lower_bridge m r n u _ δ hu h0 h1 hu1)

theorem rectangular_growth (m r n:ℕ) (hk:10^12≤(n+1:ℝ))
    (hl:1≤Real.log (n+1:ℝ)) (hm:m≤n+1) (hr:r≤2) :
    rectMoment m r (n+1)≤(1+1/10^9)*rectMoment m r n := by
  let k:ℝ := n+1
  have hk1:1<k:=by dsimp [k]; linarith
  have hk0:0<k:=by linarith
  have hlp:0<Real.log k:=by dsimp [k]; linarith
  have hi:k⁻¹<1:=(inv_lt_one₀ hk0).2 hk1
  have ha:0<1-k⁻¹:=by linarith
  have hden: k^2-1≠0:=by nlinarith
  have hrat: (1-(k+1)⁻¹)/(1-k⁻¹)=1+1/(k^2-1):=by field_simp;ring
  have hbase:0≤(Real.log k)^(2*r)*(1-k⁻¹)^m:=by positivity
  have h := rectangle_upper_combined k m r hk hl (by dsimp [k]; exact_mod_cast hm) hr
  have hmul := mul_le_mul_of_nonneg_right h hbase
  have hL:(Real.log (k+1)/Real.log k)^(2*r)*(Real.log k)^(2*r)=Real.log (k+1)^(2*r):=by
    rw [←mul_pow,div_mul_cancel₀ _ hlp.ne']
  have hI:(1+1/(k^2-1))^m*(1-k⁻¹)^m=(1-(k+1)⁻¹)^m:=by
    rw [←hrat,←mul_pow,div_mul_cancel₀ _ ha.ne']
  have hh:(Real.log (k+1)/Real.log k)^(2*r)*(1+1/(k^2-1))^m*
      (Real.log k^(2*r)*(1-k⁻¹)^m)
      =Real.log (k+1)^(2*r)*(1-(k+1)⁻¹)^m:=by
    calc
      _ = ((Real.log (k+1)/Real.log k)^(2*r)*Real.log k^(2*r))*
        ((1+1/(k^2-1))^m*(1-k⁻¹)^m):=by ring
      _ = _:=by rw [hL,hI]
  rw [hh] at hmul
  simpa [rectMoment,k,Nat.cast_add] using hmul

theorem full_moment_upper (m r n:ℕ) (u:ℝ→ℝ) (h δ:ℝ)
    (hu:Antitone u) (h0:∀ t,0≤u t) (h1:∀ t,u t≤1) (hu1:∀ t≥1,u t=0)
    (hk:10^12≤(n+1:ℝ)) (hl:1≤Real.log (n+1:ℝ)) (hm:m≤n+1) (hr:r≤2) :
    fullMoment m r n u h δ≤(1+1/10^9)*rectMoment m r n := by
  unfold fullMoment
  have hA:=full_kernel_upper m r n u h δ hu h0 h1 hu1
  have hB:=rectangular_growth m r n hk hl hm hr
  have heq : (n+1:ℝ)+1=(n+2:ℝ):=by ring
  exact hA.trans (by simpa [rectMoment,Nat.cast_add, heq] using hB)

#print axioms full_moment_lower
#print axioms rectangular_growth
#print axioms full_moment_upper
end Erdos287.CompactPole
