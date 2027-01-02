import CompactPengMarkedProductSupport
namespace Erdos287.CompactPole
noncomputable section
open MeasureTheory Set
set_option maxHeartbeats 1000000

/-- Each physical primitive at a nonnegative argument is nonnegative
and bounded by the integral of its own nonnegative partition cell. -/
theorem compact_primitive_mass_bounds {k:ℕ} (u:ℝ→ℝ) (h t:ℝ) (j:Fin k)
    (hh:0<h) (hcap:(k:ℝ)*h≤1) (ht:0≤t)
    (hu:Antitone u) (h0:∀ x,0≤u x) (hs:∀ x≤0,u x=1) (he:∀ x≥1,u x=0)
    (hc:Continuous u) :
    0≤kernelExtPrimitive (compactPhysicalCell u h j) u h 1 t ∧
    kernelExtPrimitive (compactPhysicalCell u h j) u h 1 t≤∫ x in (0:ℝ)..1,compactPhysicalCell u h j x :=by
  have hpos(x:ℝ)(hx:0≤x):0≤compactPhysicalCell u h j x:=by
    rw [compactPhysicalCell,compact_cell_shifts_agree u h x j hh hx hs he]
    exact mul_nonneg (cutoffCell_nonneg u hu h0 j (x/h)) (by positivity)
  have hfc:Continuous (compactPhysicalCell u h j):=(kernel_safe_cell_smooth u h _ _ 0 hh (contDiff_zero.mpr hc) he).continuous
  by_cases ht':t≤1
  · rw [kernel_ext_primitive_right _ _ _ _ _ hh hs ht]
    constructor
    · exact intervalIntegral.integral_nonneg ht' (fun x hx=>hpos x (ht.trans hx.1))
    · have hA:0≤∫ x in (0:ℝ)..t,compactPhysicalCell u h j x:=intervalIntegral.integral_nonneg ht (fun x hx=>hpos x hx.1)
      have hB:=intervalIntegral.integral_add_adjacent_intervals (hfc.intervalIntegrable (μ:=volume) 0 t) (hfc.intervalIntegrable (μ:=volume) t 1)
      linarith
  · have hz:=compact_cell_primitive_zero_local u h t j hh hs he
      (le_trans (le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt j.isLt) hh.le) hcap) (le_of_not_ge ht'))
      ((mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt j.isLt) hh.le).trans hcap)
    rw [hz]
    exact ⟨le_rfl,intervalIntegral.integral_nonneg (by norm_num) (fun x hx=>hpos x hx.1)⟩

theorem compact_primitive_mass_sum {k:ℕ} (u:ℝ→ℝ) (h:ℝ)
    (hh:0<h) (hu:Antitone u) (h0:∀ x,0≤u x) (h1:∀ x,u x≤1)
    (hs:∀ x≤0,u x=1) (he:∀ x≥1,u x=0) (hc:Continuous u):
    (∑ j:Fin k,∫ x in (0:ℝ)..1,compactPhysicalCell u h j x)≤1:=by
  classical
  have hi(j:Fin k):IntervalIntegrable (compactPhysicalCell u h j) volume 0 1:=
    ((kernel_safe_cell_smooth u h _ _ 0 hh (contDiff_zero.mpr hc) he).continuous).intervalIntegrable 0 1
  rw [←intervalIntegral.integral_finsetSum (s:=Finset.univ) (fun j _=>hi j)]
  have hbound (x:ℝ)(hx: x∈Icc (0:ℝ) 1):
      (∑ j:Fin k,compactPhysicalCell u h j x)≤1:=by
    simp_rw [compactPhysicalCell,compact_cell_shifts_agree u h x _ hh hx.1 hs he]
    rw [←Finset.sum_mul]
    have hsum:(∑ j:Fin k,cutoffCell u (j:ℕ) (x/h))≤1:=by
      cases k with
      | zero => simp
      | succ k =>
        rw [Fin.sum_univ_eq_sum_range (fun j=>cutoffCell u j (x/h)),cutoffCell_sum]
        exact h1 _
    have hxx:0≤x/h:=div_nonneg hx.1 hh.le
    have hfac:0≤1/(1+x/h):=by positivity
    calc
      _≤1*(1/(1+x/h)):=mul_le_mul_of_nonneg_right hsum hfac
      _≤1:=by
        rw [one_mul]
        exact (div_le_one (by linarith : 0<1+x/h)).2 (by linarith)
  calc
    _≤∫ x in (0:ℝ)..1,(1:ℝ):=
      intervalIntegral.integral_mono_on (by norm_num) (by exact (continuous_finsetSum _ (fun j _=>(kernel_safe_cell_smooth u h _ _ 0 hh (contDiff_zero.mpr hc) he).continuous)).intervalIntegrable 0 1) (intervalIntegrable_const) hbound
    _=1:=by simp
#print axioms compact_primitive_mass_bounds
#print axioms compact_primitive_mass_sum
end
end Erdos287.CompactPole
