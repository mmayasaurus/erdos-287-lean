import HighPrimeHoleBarrier
import RoughAmbientPoly
open Filter
open scoped Topology
namespace Erdos287
theorem eventual_sparse_high_start_impossible (d f g h J b:ℕ)
    (hgap:h+1≤g) (hfg:f<g):
    ∀ᶠ r:ℕ in atTop,∀ M a:ℕ,∀ A:Finset ℕ,
    2^(4*g*r)≤M→M≤2^(4*d*r)→a≤M/2→
    (∀ x∈A,0<x∧x≤M)→
    Nat.lcmUpto M/Nat.lcmUpto (2^(4*f*r))∣∑ x∈A,Nat.lcmUpto M/x→
    (Finset.Icc a M\A).card≤2^(4*h*r)*J*((4*d+4)*r)^b→False := by
  obtain ⟨M0,hM0⟩:=eventually_atTop.mp eventual_high_half_prime_hole_bound
  filter_upwards [eventual_scaled_poly (4*d+4) (b+1) (5*J),eventual_scaled_poly 1 0 M0,
    eventually_ge_atTop (1:ℕ)] with r hpoly hthreshold hr
  intro M a A hMlo hMhi ha hA hpass hholes
  let n:=(4*d+4)*r
  have hr0:0<r:=by omega
  have hg:0<g:=by omega
  have hMtop:M0≤M:=by
    have he:r≤4*g*r:=by nlinarith only [hg,hr0]
    exact (by simpa using hthreshold : M0≤2^r).trans ((Nat.pow_le_pow_right (by decide) he).trans hMlo)
  have hB:2^(4*f*r)≤M/2:=by
    apply (Nat.le_div_iff_mul_le (by decide:0<2)).mpr
    calc
      _=2^(4*f*r+1):=by rw [pow_succ]
      _≤2^(4*g*r):=Nat.pow_le_pow_right (by decide) (by nlinarith only [hfg,hr0])
      _≤M:=hMlo
  have hM1:1<M:=(show 1<2^1 by decide).trans_le ((Nat.pow_le_pow_right (by decide) (by nlinarith only [hg,hr0]:1≤4*g*r)).trans hMlo)
  have hlog:Real.log (M:ℝ)≤n:=by
    have hh:=Real.log_le_log (by exact_mod_cast (show 0<M by omega)) (show (M:ℝ)≤(2:ℝ)^(4*d*r) by exact_mod_cast hMhi)
    rw [Real.log_pow] at hh
    have hl:Real.log 2≤1:=by have h:=Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num);norm_num at h;exact h
    have hle:=mul_le_mul_of_nonneg_left hl (show (0:ℝ)≤((4*d*r:ℕ):ℝ) by positivity)
    have hn:4*d*r≤n:=by dsimp [n];nlinarith only
    exact hh.trans (hle.trans (by simpa using (show ((4*d*r:ℕ):ℝ)≤(n:ℝ) by exact_mod_cast hn)))
  have hbound:=hM0 M hMtop a (2^(4*f*r)) A ha hB hA hpass
  have hlogpos:0<Real.log (M:ℝ):=Real.log_pos (by exact_mod_cast hM1)
  have hreal:(M:ℝ)≤5*((Finset.Icc a M\A).card:ℝ)*n:=by
    have h1:(M:ℝ)/Real.log M≤5*((Finset.Icc a M\A).card:ℝ):=by linarith
    have h2:=(div_le_iff₀ hlogpos).mp h1
    exact h2.trans (mul_le_mul_of_nonneg_left hlog (by positivity))
  have hnat:M≤5*(Finset.Icc a M\A).card*n:=by exact_mod_cast hreal
  have hpol:5*J*n^(b+1)≤2^r:=by simpa [n] using hpoly
  have hholes0:(Finset.Icc a M\A).card≤2^(4*h*r)*J*n^b:=hholes
  have htemp:=Nat.mul_le_mul_right n (Nat.mul_le_mul_left 5 hholes0)
  have hn':M≤2^(4*h*r)*(5*J*n^(b+1)):=hnat.trans (htemp.trans (by rw [pow_succ];ring_nf;exact le_rfl))
  have hlast:M≤2^(4*h*r+r):=by
    rw [pow_add]
    exact hn'.trans (Nat.mul_le_mul_left _ hpol)
  have hlt:4*h*r+r<4*g*r:=by nlinarith only [hgap,hr0]
  exact (not_le_of_gt ((Nat.pow_lt_pow_right (by decide) hlt).trans_le hMlo)) hlast
#print axioms eventual_sparse_high_start_impossible
end Erdos287
