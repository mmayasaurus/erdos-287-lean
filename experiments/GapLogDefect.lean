module
public import GapLogRatio
@[expose] public section
namespace Erdos287
set_option maxHeartbeats 0

noncomputable def gapOneMass : List Nat → ℝ
  | [] | [_] => 0
  | a::b::xs => (if b=a+1 then 1/(a:ℝ) else 0) + gapOneMass (b::xs)

theorem gap_log_step_defect (a b : Nat) (ha : 0<a) (hab : a<b) (hgap : b≤a+2) :
    Real.log (b:ℝ) - Real.log (a:ℝ) + (if b=a+1 then 1/(a:ℝ) else 0) ≤ 2/(a:ℝ) := by
  by_cases h : b=a+1
  · subst b
    have ha' : (0:ℝ)<a := by exact_mod_cast ha
    have hb' : (0:ℝ)<((a+1:Nat):ℝ) := by positivity
    have hh := Real.log_le_sub_one_of_pos (div_pos hb' ha')
    rw [Real.log_div hb'.ne' ha'.ne'] at hh
    have eq : ((a+1:Nat):ℝ)/a-1=1/(a:ℝ) := by push_cast; field_simp; ring
    rw [eq] at hh
    simp only [if_true,if_pos rfl]
    rw [show (2:ℝ)/a=2*(1/a) by ring]
    linarith
  · simp only [if_neg h,add_zero]
    exact gap_log_step a b ha hab hgap

theorem gap_log_defect_telescope (a : Nat) (ys : List Nat) (ha : 0<a)
    (hg : smallGaps (a::ys)) :
    Real.log (((a::ys).getLast (by simp)):ℝ) - Real.log (a:ℝ) +
      2/(((a::ys).getLast (by simp)):ℝ) + gapOneMass (a::ys) ≤
      2*(unitSum (a::ys):ℝ) := by
  induction ys generalizing a with
  | nil => simp [unitSum,gapOneMass,div_eq_mul_inv]
  | cons b zs ih =>
    obtain ⟨hab,hgap,hrest⟩ := hg
    have hb := ha.trans hab
    have h1 := gap_log_step_defect a b ha hab hgap
    have h2 := ih b hb hrest
    simp only [List.getLast_cons_cons] at *
    simp only [gapOneMass,unitSum,List.map_cons,List.sum_cons,Rat.cast_add,Rat.cast_div,Rat.cast_one,Rat.cast_natCast] at *
    rw [show (2:ℝ)/a=2*(1/a) by ring] at h1
    linarith [h1,h2]

theorem gap_defect_ratio_bound (a : Nat) (ys : List Nat) (ha : 0<a)
    (hg : smallGaps (a::ys)) (he : unitSum (a::ys)=1) :
    (((a::ys).getLast (by simp)):ℝ) ≤
    Real.exp (2-gapOneMass (a::ys)-2/(((a::ys).getLast (by simp)):ℝ))*(a:ℝ) := by
  have hh := gap_log_defect_telescope a ys ha hg
  rw [he,Rat.cast_one] at hh
  let M := (a::ys).getLast (by simp)
  have hM : 0<M := by
    have hm : M∈a::ys := List.getLast_mem (by simp)
    rcases List.mem_cons.mp hm with h|h
    · simpa [h] using ha
    · exact ha.trans ((List.pairwise_cons.mp (smallGaps_ordered _ hg)).1 _ h)
  have ha' : (0:ℝ)<a := by exact_mod_cast ha
  have hM' : (0:ℝ)<M := by exact_mod_cast hM
  change Real.log (M:ℝ)-Real.log (a:ℝ)+2/(M:ℝ)+gapOneMass (a::ys)≤2*1 at hh
  have hlog : Real.log ((M:ℝ)/a) ≤ 2-gapOneMass (a::ys)-2/(M:ℝ) := by
    rw [Real.log_div hM'.ne' ha'.ne']
    linarith
  have hquot := (Real.log_le_iff_le_exp (div_pos hM' ha')).mp hlog
  exact (div_le_iff₀ ha').mp hquot

#print axioms gap_log_step_defect
#print axioms gap_log_defect_telescope
#print axioms gap_defect_ratio_bound
end Erdos287
