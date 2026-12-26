import RoundedFourierBudget
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Divisors
open scoped BigOperators
namespace Erdos287
/-- Choose the Fourier energy threshold logarithmically rather than
    assuming any exponential inequalities as input. -/
theorem log_fourier_threshold (p N:ℕ) (hp:0<p)
    (hN:2*Real.log (2*(p:ℝ))≤(N:ℝ)) :
    2*(p:ℝ)<(2:ℝ)^N ∧
    Real.exp (-2*Real.log (2*(p:ℝ)))≤1/(2*(p:ℝ)) ∧
    0≤Real.log (2*(p:ℝ)) := by
  have hp1 : (1:ℝ)≤p := by exact_mod_cast hp
  have hl : 0<Real.log (2*(p:ℝ)) := Real.log_pos (by linarith)
  have hn : (0:ℝ)<N := by linarith
  have hl2 : (1/2:ℝ)<Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hm := mul_lt_mul_of_pos_left hl2 hn
  have hh : Real.log (2*(p:ℝ))<Real.log ((2:ℝ)^N) := by
    rw [Real.log_pow]
    linarith
  refine ⟨(Real.log_lt_log_iff (by positivity) (by positivity)).mp hh, ?_, hl.le⟩
  have hneg : -2*Real.log (2*(p:ℝ))≤ -Real.log (2*(p:ℝ)) := by linarith
  calc
    _≤Real.exp (-Real.log (2*(p:ℝ))) := Real.exp_le_exp.mpr hneg
    _=_ := by rw [Real.exp_neg,Real.exp_log (by positivity)]; ring
#print axioms log_fourier_threshold
end Erdos287

namespace Erdos287
/-- A global bound on the divisor count up to (H+2)p gives a
    size bound for every zero-sum-free inverse row, with no free
    Fourier or rounding parameters remaining. -/
theorem log_inverse_row_budget (p : ℕ) [NeZero p]
    (J:Finset ℕ) (w:ℕ→ZMod p) (H R:ℕ)
    (hH:H≤p)
    (hJ:∀ j∈J,0<j ∧ j≤H ∧ (j:ZMod p)*w j=1)
    (hzero:∀ S⊆J,S.Nonempty→(∑ j∈S,w j)≠0)
    (hdiv:∀ n:ℕ,0<n→n≤(H+2)*p→n.divisors.card≤R) :
    (J.card:ℝ)<2*Real.log (2*(p:ℝ)) ∨
    (J.card:ℝ)≤28*R ∨
    (J.card:ℝ)^3≤128*(R:ℝ)^2*(H:ℝ)^2*Real.log (2*(p:ℝ)) := by
  classical
  by_cases hn : (J.card:ℝ)<2*Real.log (2*(p:ℝ))
  · exact Or.inl hn
  right
  have hp : 0<p := Nat.pos_of_ne_zero (NeZero.ne p)
  obtain ⟨hs,hd,he⟩ := log_fourier_threshold p J.card hp (le_of_not_gt hn)
  apply rounded_fourier_budget p J w H R (Real.log (2*(p:ℝ))) hJ hzero hs hd he hH
  intro t ht s hsb
  have hpR : (0:ℝ)<p := by exact_mod_cast hp
  have hNc : (0:ℝ)<J.card := by
    have hlog := Real.log_pos (show (1:ℝ)<2*(p:ℝ) by
      have hp1 : (1:ℝ)≤p := by exact_mod_cast hp
      linarith)
    linarith
  let x := Real.sqrt (2 * Real.log (2*(p:ℝ))/J.card)
  have hx : x≤1 := by
    apply (Real.sqrt_le_iff).2
    constructor
    · norm_num
    · rw [one_pow]
      apply (div_le_iff₀ hNc).2
      simpa using (le_of_not_gt hn)
  have hU : Nat.ceil ((p:ℝ)*x)≤p := Nat.ceil_le.mpr (by nlinarith)
  have hB : Nat.ceil ((H:ℝ)*(Nat.ceil ((p:ℝ)*x):ℝ)/p)≤H := by
    apply Nat.ceil_le.mpr
    apply (div_le_iff₀ hpR).2
    have hh : (Nat.ceil ((p:ℝ)*x):ℝ)≤p := by exact_mod_cast hU
    exact mul_le_mul_of_nonneg_left hh (by positivity)
  have habs : |s|≤(H:ℤ)+1 := by
    change |s|≤(Nat.ceil ((H:ℝ)*(Nat.ceil ((p:ℝ)*x):ℝ)/p)+1:ℕ) at hsb
    exact hsb.trans (by exact_mod_cast Nat.add_le_add_right hB 1)
  let v : ℤ := (t.val:ℤ)+s*p
  have hval : (t.val:ℤ)<p := by exact_mod_cast t.val_lt
  have hv0 : v≠0 := by
    intro hv
    apply ht
    have hcast := congrArg (fun z:ℤ=>(z:ZMod p)) hv
    simpa [v,ZMod.natCast_zmod_val] using hcast
  have hvbound : |v|≤((H+2)*p:ℕ) := by
    calc
      |v|≤|(t.val:ℤ)|+|s*p| := abs_add_le _ _
      _≤((H+2)*p:ℕ) := by
        rw [abs_mul,abs_of_nonneg (show (0:ℤ)≤p by positivity),
          abs_of_nonneg (show (0:ℤ)≤t.val by positivity)]
        push_cast
        have hh := mul_le_mul_of_nonneg_right habs (show (0:ℤ)≤p by positivity)
        linarith
  have hnat : v.natAbs≤(H+2)*p := by
    apply Int.ofNat_le.mp
    rw [Int.natCast_natAbs]
    exact hvbound
  have hpos : 0<v.natAbs := Int.natAbs_pos.mpr hv0
  apply le_trans (Finset.card_le_card (t := v.natAbs.divisors) ?_) (hdiv _ hpos hnat)
  intro j hj
  have hjd := (Finset.mem_filter.mp hj).2
  exact Nat.mem_divisors.mpr ⟨Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hjd),by omega⟩
#print axioms log_inverse_row_budget
end Erdos287
