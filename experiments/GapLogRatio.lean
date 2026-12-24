module
public import GapLowerMass
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
@[expose] public section
namespace Erdos287
set_option maxHeartbeats 0

/-- Each adjacent gap contributes at most twice the reciprocal of
its smaller denominator to the logarithm of the endpoint ratio. -/
theorem gap_log_step (a b : Nat) (ha : 0<a) (hab : a<b) (hgap : b≤a+2) :
    Real.log (b:ℝ) - Real.log (a:ℝ) ≤ 2/(a:ℝ) := by
  have ha' : (0:ℝ)<a := by exact_mod_cast ha
  have hb' : (0:ℝ)<b := by exact_mod_cast (ha.trans hab)
  have hh := Real.log_le_sub_one_of_pos (div_pos hb' ha')
  rw [Real.log_div hb'.ne' ha'.ne'] at hh
  apply hh.trans
  have hgap' : (b:ℝ) ≤ a+2 := by exact_mod_cast hgap
  have eq : (b:ℝ)/a-1 = (b-a)/a := by field_simp <;> ring
  rw [eq]
  exact (div_le_div_iff_of_pos_right ha').mpr (by linarith)

/-- Exact telescoping lower bound for a gap-two list, including the
last reciprocal term. It is valid at every scale. -/
theorem gap_log_telescope (a : Nat) (ys : List Nat) (ha : 0<a)
    (hg : smallGaps (a::ys)) :
    Real.log (((a::ys).getLast (by simp)):ℝ) - Real.log (a:ℝ) +
      2/(((a::ys).getLast (by simp)):ℝ) ≤ 2* (unitSum (a::ys):ℝ) := by
  induction ys generalizing a with
  | nil => simp [unitSum,div_eq_mul_inv]
  | cons b zs ih =>
    obtain ⟨hab,hgap,hrest⟩ := hg
    have hb := ha.trans hab
    have h1 := gap_log_step a b ha hab hgap
    have h2 := ih b hb hrest
    simp only [List.getLast_cons_cons] at *
    simp only [unitSum,List.map_cons,List.sum_cons,Rat.cast_add,Rat.cast_div,Rat.cast_one,Rat.cast_natCast] at *
    rw [show (2:ℝ)/a=2*(1/a) by ring] at h1
    linarith [h1,h2]

theorem gap_minimum_exp_bound (a : Nat) (ys : List Nat) (ha : 0<a)
    (hg : smallGaps (a::ys)) (he : unitSum (a::ys)=1) :
    (((a::ys).getLast (by simp)):ℝ) ≤ Real.exp 2 * (a:ℝ) := by
  have hh := gap_log_telescope a ys ha hg
  rw [he,Rat.cast_one] at hh
  let M := (a::ys).getLast (by simp)
  have hM : 0<M := by
    have hm : M∈a::ys := List.getLast_mem (by simp)
    rcases List.mem_cons.mp hm with h|h
    · simpa [h] using ha
    · exact ha.trans ((List.pairwise_cons.mp (smallGaps_ordered _ hg)).1 _ h)
  have ha' : (0:ℝ)<a := by exact_mod_cast ha
  have hM' : (0:ℝ)<M := by exact_mod_cast hM
  change Real.log (M:ℝ)-Real.log (a:ℝ)+2/(M:ℝ)≤2*1 at hh
  have hlog : Real.log ((M:ℝ)/a) ≤ 2 := by
    rw [Real.log_div hM'.ne' ha'.ne']
    linarith [div_nonneg (show (0:ℝ)≤2 by norm_num) hM'.le]
  have hquot := (Real.log_le_iff_le_exp (div_pos hM' ha')).mp hlog
  exact (div_le_iff₀ ha').mp hquot

#print axioms gap_log_step
#print axioms gap_log_telescope
#print axioms gap_minimum_exp_bound
end Erdos287
