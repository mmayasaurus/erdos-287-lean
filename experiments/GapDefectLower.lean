module
public import GapLogDefect
@[expose] public section
namespace Erdos287
set_option maxHeartbeats 0

/-- Number of gap-one edges. -/
def gapOneCount : List Nat → Nat
  | [] | [_] => 0
  | a::b::xs => (if b=a+1 then 1 else 0) + gapOneCount (b::xs)

theorem gapOneMass_card_lower (xs : List Nat) (M : Nat) (hM : 0<M)
    (hpos : ∀ d∈xs,0<d) (hmax : ∀ d∈xs,d≤M) :
    (gapOneCount xs:ℝ)/M ≤ gapOneMass xs := by
  induction xs with
  | nil => simp [gapOneCount,gapOneMass]
  | cons a ys ih =>
    cases ys with
    | nil => simp [gapOneCount,gapOneMass]
    | cons b zs =>
      have hh := ih (fun d hd=>hpos d (by simp [hd])) (fun d hd=>hmax d (by simp [hd]))
      have ha : (0:ℝ)<a := by exact_mod_cast hpos a (by simp)
      have hm : (0:ℝ)<M := by exact_mod_cast hM
      have hle : (a:ℝ)≤M := by exact_mod_cast hmax a (by simp)
      have hrec : (1:ℝ)/M≤1/a := (div_le_div_iff₀ hm ha).mpr (by simpa using hle)
      by_cases he : b=a+1
      · simp only [gapOneCount,gapOneMass,if_pos he,Nat.cast_add,Nat.cast_one,add_div]
        linarith
      · simp only [gapOneCount,gapOneMass,if_neg he,zero_add]
        exact hh

theorem gap_defect_count_ratio (a : Nat) (ys : List Nat) (M : Nat)
    (ha : 0<a) (hM : 0<M) (hm : (a::ys).getLast (by simp)=M)
    (hpos : ∀ d∈a::ys,0<d) (hmax : ∀ d∈a::ys,d≤M)
    (hg : smallGaps (a::ys)) (he : unitSum (a::ys)=1) :
    (M:ℝ) ≤ Real.exp (2-(gapOneCount (a::ys):ℝ)/M-2/(M:ℝ))*(a:ℝ) := by
  have hh := gap_defect_ratio_bound a ys ha hg he
  rw [hm] at hh
  have hmass := gapOneMass_card_lower (a::ys) M hM hpos hmax
  have ha' : (0:ℝ)≤a := by exact_mod_cast ha.le
  apply hh.trans
  apply mul_le_mul_of_nonneg_right _ ha'
  apply Real.exp_le_exp.mpr
  linarith

#print axioms gapOneMass_card_lower
#print axioms gap_defect_count_ratio
end Erdos287
