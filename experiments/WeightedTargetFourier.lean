import TargetFourierCount
open scoped BigOperators
namespace Erdos287
open AddChar

/-- A nonuniform subset weight. Keeping the two factors distinct
allows a tilted selection distribution instead of uniform half-density. -/
def subsetTilt (J S:Finset ℕ) (a b:ℕ→ℂ):ℂ :=
  (∏ j∈S,b j)*∏ j∈J\S,a j

theorem weighted_subset_character_product (p:ℕ) [NeZero p]
    (J:Finset ℕ) (w:ℕ→ZMod p) (a b:ℕ→ℂ) (t:ZMod p):
    (∏ j∈J,(b j*ZMod.stdAddChar (t*w j)+a j)) =
      ∑ S∈J.powerset,subsetTilt J S a b * ZMod.stdAddChar (t*∑ j∈S,w j) := by
  classical
  rw [Finset.prod_add]
  apply Finset.sum_congr rfl
  intro S hS
  rw [Finset.prod_mul_distrib]
  have hchar:(∏ j∈S,ZMod.stdAddChar (t*w j)) =
      ZMod.stdAddChar (t*∑ j∈S,w j) := by
    rw [Finset.mul_sum]
    clear hS
    induction S using Finset.induction_on with
    | empty => simp
    | @insert j S hj ih => simp [Finset.prod_insert hj,Finset.sum_insert hj,AddChar.map_add_eq_mul,ih]
  rw [hchar]
  unfold subsetTilt
  ring

theorem weighted_subset_target_fourier (p:ℕ) [NeZero p]
    (J:Finset ℕ) (w:ℕ→ZMod p) (a b:ℕ→ℂ) (r:ZMod p):
    (∑ t:ZMod p,ZMod.stdAddChar (-(t*r))*∏ j∈J,(b j*ZMod.stdAddChar (t*w j)+a j)) =
      (p:ℂ)*∑ S∈J.powerset.filter (fun S=>∑ j∈S,w j=r),subsetTilt J S a b := by
  classical
  simp_rw [weighted_subset_character_product,Finset.mul_sum]
  rw [Finset.sum_comm]
  have he:∀ S∈J.powerset,(∑ t:ZMod p,ZMod.stdAddChar (-(t*r)) *
      (subsetTilt J S a b * ZMod.stdAddChar (t*∑ j∈S,w j))) =
      subsetTilt J S a b * (if (∑ j∈S,w j)=r then (p:ℂ) else 0) := by
    intro S hS
    have hh:∀ t:ZMod p,-(t*r)+t*∑ j∈S,w j=t*((∑ j∈S,w j)-r):=by intro t;ring
    -- regroup the constant weight out of the character sum
    calc
      _ = subsetTilt J S a b * (∑ t:ZMod p,ZMod.stdAddChar (t*((∑ j∈S,w j)-r))) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro t ht
        rw [←hh]
        simp [AddChar.map_add_eq_mul]
        ring
      _ = _ := by simp [cyclic_character_filter,sub_eq_zero]
  simp_rw [←Finset.mul_sum] at he ⊢
  rw [Finset.sum_congr rfl he,Finset.mul_sum]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i hi
  split_ifs <;> simp [mul_comm]
  
/-- A positive real major-arc contribution beating the entire minor
norm budget forces a matching subset even for tilted weights. -/
theorem weighted_major_minor_target (p:ℕ) [NeZero p]
    (J:Finset ℕ) (w:ℕ→ZMod p) (a b:ℕ→ℂ) (r:ZMod p)
    (Major:Finset (ZMod p)) (B:ℝ)
    (hmajor:B < (∑ t∈Major,ZMod.stdAddChar (-(t*r))*∏ j∈J,(b j*ZMod.stdAddChar (t*w j)+a j)).re)
    (hminor:∑ t∈Finset.univ\Major,‖ZMod.stdAddChar (-(t*r))*∏ j∈J,(b j*ZMod.stdAddChar (t*w j)+a j)‖≤B):
    ∃ S⊆J,∑ j∈S,w j=r := by
  classical
  by_contra! hn
  let F:=fun t:ZMod p=>ZMod.stdAddChar (-(t*r))*∏ j∈J,(b j*ZMod.stdAddChar (t*w j)+a j)
  have hz:J.powerset.filter (fun S=>∑ j∈S,w j=r)=∅:=by
    ext S
    simp only [Finset.mem_filter,Finset.mem_powerset,Finset.notMem_empty,iff_false]
    exact fun h=>hn S h.1 h.2
  have ht:∑ t:ZMod p,F t=0:=by
    dsimp [F]
    rw [weighted_subset_target_fourier p J w a b r,hz]
    simp
  have hsplit:=Finset.sum_sdiff (f:=F) (Finset.subset_univ Major)
  rw [ht] at hsplit
  have hnorm:=norm_sum_le (Finset.univ\Major) F
  change ‖∑ t∈Finset.univ\Major,F t‖≤_ at hnorm
  have he:(∑ t∈Major,F t)=-(∑ t∈Finset.univ\Major,F t):=by linear_combination hsplit
  have hr: (∑ t∈Major,F t).re≤‖∑ t∈Major,F t‖:=Complex.re_le_norm _
  have hr2 := hr
  conv_rhs at hr2 => rw [he,norm_neg]
  exact (not_lt_of_ge (hr2.trans (hnorm.trans hminor))) hmajor

#print axioms weighted_subset_target_fourier
#print axioms weighted_major_minor_target
end Erdos287
