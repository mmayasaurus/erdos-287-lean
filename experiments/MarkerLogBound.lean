import MarkerGridFactor
import Mathlib.NumberTheory.LSeries.WeakPNT
open Filter
open scoped BigOperators Topology
namespace Erdos287

/-- LCM asymptotics furnish a concrete eventually valid linear
upper bound for the logarithm of the cofactor grid. -/
theorem eventually_lcm_log_two :
    ∃ B:ℕ,∀ k≥B, Real.log (Nat.lcmUpto k:ℝ)≤2*(k:ℝ) := by
  have h:=Nat.tendsto_log_lcmUpto_div_atTop.eventually (gt_mem_nhds (show (1:ℝ)<2 by norm_num))
  rw [eventually_atTop] at h
  obtain ⟨B,hB⟩:=h
  refine ⟨max B 1,?_⟩
  intro k hk
  have hk0:(0:ℝ)<k:=by exact_mod_cast (show 0<k by omega)
  have hh:=hB k ((le_max_left _ _).trans hk)
  exact ((div_lt_iff₀ hk0).mp hh).le

/-- Elementary log bound: any smooth or other core on a grid
of D and at most n sites has entropy at most log(D)+log(n+1).
This retains only the logarithmic overhead of the total mass. -/
theorem grid_entropy_log_upper (U:Finset ℕ) (D n:ℕ)
    (hD:0<D) (hU:∀ i∈U,0 < i ∧ i∣D) (hn:U.card≤n) :
    Real.log ((subsetValues U (fun i=>(1:ℚ)/i)).card:ℝ)≤
      Real.log (D:ℝ)+Real.log ((n:ℝ)+1) := by
  have hb:∑ i∈U,D/i≤D*n:=by
    calc
      _ ≤ ∑ _i∈U,D:=Finset.sum_le_sum (fun i hi=>Nat.div_le_self _ _)
      _ = U.card*D:=by simp [nsmul_eq_mul]
      _ ≤ D*n:=by rw [mul_comm U.card D]; exact Nat.mul_le_mul_left _ hn
  have hc := reciprocal_grid_subset_values U D (D*n) hD hU hb
  have hc0:0<(subsetValues U (fun i=>(1:ℚ)/i)).card:=by
    apply Finset.card_pos.mpr
    exact ⟨0,Finset.mem_image.mpr ⟨∅,by simp,by simp⟩⟩
  have hle:((subsetValues U (fun i=>(1:ℚ)/i)).card:ℝ)≤(D:ℝ)*(n+1) := by
    have hh : (subsetValues U (fun i=>(1:ℚ)/i)).card≤D*(n+1):=by
      rw [Nat.mul_succ]
      omega
    exact_mod_cast hh
  calc
    _ ≤ Real.log ((D:ℝ)*(n+1)):=Real.log_le_log (by exact_mod_cast hc0) hle
    _ = _ := Real.log_mul (by positivity) (by positivity)

#print axioms eventually_lcm_log_two
#print axioms grid_entropy_log_upper
end Erdos287

namespace Erdos287
/-- Numerical bridge from a top-marker cofactor height to the
exact small-numerator condition. The analytical estimates for
large n provide these two log inequalities. -/
theorem marker_log_small_numerator (U:Finset ℕ) (p D k:ℕ)
    (hp:0<p) (hD:0<D) (hk:0<k) (hcard:U.card≤k)
    (hlog:Real.log (D:ℝ)+Real.log (k:ℝ)<Real.log (p:ℝ)) :
    (∑ n∈U,D/(n/p))<p := by
  have hbound:∑ n∈U,D/(n/p)≤D*k:=by
    calc
      _≤∑ _n∈U,D:=Finset.sum_le_sum (fun n hn=>Nat.div_le_self _ _)
      _=U.card*D:=by simp
      _≤D*k:=by rw [mul_comm U.card D];exact Nat.mul_le_mul_left _ hcard
  have hDk:(0:ℝ)<(D:ℝ)*k:=by positivity
  have hh:Real.log ((D:ℝ)*k)<Real.log (p:ℝ):=by
    rw [Real.log_mul (by positivity) (by positivity)]
    exact hlog
  have hlt: (D:ℝ)*k<p := (Real.log_lt_log_iff hDk (by positivity)).mp hh
  exact hbound.trans_lt (by exact_mod_cast hlt)
#print axioms marker_log_small_numerator
end Erdos287
