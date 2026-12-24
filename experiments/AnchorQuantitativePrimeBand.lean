module
public import AnchorPrimeForbidden
public import Mathlib.NumberTheory.LSeries.WeakPNT
@[expose] public section
namespace Erdos287
open Filter
open scoped Topology
set_option maxHeartbeats 0
/-- The ordinary prime number theorem provides a quantitative number
of primes in any fixed relative subinterval. -/
theorem eventually_prime_count_band (c d : ℝ) (hc : 0<c) (hcd : c<d) (hd : d ≤ 1) :
    ∃ B : Nat,∀ M : Nat,B ≤ M →
      ∃ O : Finset Nat, ((d-c)/2)*(M:ℝ) ≤ (O.card:ℝ)*Real.log M ∧
        ∀ p ∈ O,p.Prime ∧ c*(M:ℝ)<p ∧ (p:ℝ) ≤ d*(M:ℝ) := by
  classical
  have hdpos := hc.trans hcd
  have hlim (u : ℝ) (hu : 0<u) :
      Tendsto (fun x : ℝ=>Chebyshev.theta (u*x)/x) atTop (𝓝 u) := by
    have ht := (Chebyshev.tendsto_theta_div_atTop.comp (tendsto_id.const_mul_atTop hu)).mul_const u
    simp only [one_mul] at ht
    apply ht.congr' 
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    simp only [Function.comp_apply,id_eq,Pi.div_apply]
    field_simp
  have hdiff : Tendsto (fun x : ℝ=>(Chebyshev.theta (d*x)-Chebyshev.theta (c*x))/x) atTop (𝓝 (d-c)) := by
    convert (hlim d hdpos).sub (hlim c hc) using 1
    ext x
    simp [sub_div]
  have hEv : ∀ᶠ x : ℝ in atTop, (d-c)/2 < (Chebyshev.theta (d*x)-Chebyshev.theta (c*x))/x :=
    hdiff.eventually_const_lt (by linarith)
  have hNat := tendsto_natCast_atTop_atTop.eventually hEv
  rw [eventually_atTop] at hNat
  obtain ⟨B,hB⟩ := hNat
  refine ⟨max B 1,?_⟩
  intro M hM
  have hMpos : (0:ℝ)<M := by exact_mod_cast (show 0<M by omega)
  have hcdM := mul_le_mul_of_nonneg_right hcd.le hMpos.le
  have hfloor : ⌊c*(M:ℝ)⌋₊ ≤ ⌊d*(M:ℝ)⌋₊ := Nat.floor_mono hcdM
  let O := (Nat.primesLE ⌊d*(M:ℝ)⌋₊) \ (Nat.primesLE ⌊c*(M:ℝ)⌋₊)
  have hO : ∀ p ∈ O,p.Prime ∧ c*(M:ℝ)<p ∧ (p:ℝ) ≤ d*(M:ℝ) := by
    intro p hp
    have hh := Finset.mem_sdiff.mp hp
    have h1 := Nat.mem_primesLE.mp hh.1
    have h2 : ¬p ≤ ⌊c*(M:ℝ)⌋₊ := fun h=>hh.2 (Nat.mem_primesLE.mpr ⟨h,h1.2⟩)
    refine ⟨h1.2,?_,?_⟩
    · have hh := Nat.lt_floor_add_one (c*(M:ℝ))
      have hh' : (⌊c*(M:ℝ)⌋₊:ℝ)+1 ≤ p := by exact_mod_cast (show ⌊c*(M:ℝ)⌋₊+1 ≤ p by omega)
      linarith
    · exact (Nat.le_floor_iff (by positivity)).mp h1.1
  have hsum : Chebyshev.theta (d*(M:ℝ))-Chebyshev.theta (c*(M:ℝ)) = ∑ p ∈ O, Real.log (p:ℝ) := by
    rw [Chebyshev.theta_eq_sum_primesLE,Chebyshev.theta_eq_sum_primesLE]
    have hh := Finset.sum_sdiff (f:=fun p : Nat=>Real.log (p:ℝ)) (Nat.primesLE_mono hfloor)
    dsimp [O]
    linarith
  have hupper : (∑ p ∈ O,Real.log (p:ℝ)) ≤ (O.card:ℝ)*Real.log M := by
    calc
      _  ≤  ∑ p ∈ O,Real.log M := by
        apply Finset.sum_le_sum
        intro p hp
        obtain ⟨hpr,hlo,hhi⟩ := hO p hp
        apply Real.log_le_log (by exact_mod_cast hpr.pos)
        exact hhi.trans (by nlinarith)
      _ = _ := by simp
  have h := hB M ((le_max_left _ _).trans hM)
  change (d-c)/2 < (Chebyshev.theta (d*(M:ℝ))-Chebyshev.theta (c*(M:ℝ)))/(M:ℝ) at h
  have hh := (lt_div_iff₀ hMpos).mp h
  rw [hsum] at hh
  exact ⟨O,hh.le.trans hupper,hO⟩
#print axioms eventually_prime_count_band
end Erdos287
