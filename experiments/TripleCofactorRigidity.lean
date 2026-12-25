import Mathlib.Tactic
set_option maxRecDepth 100000
set_option maxHeartbeats 0
/-! If every pair of weights is nonzero/distinct up to sign, collisions
among three binary choices must be complementary. Two distinct
complementary collisions are impossible in odd characteristic. -/
theorem triple_collision_complement {F : Type*} [Field F]
    (a b c : F) (ha : a≠0) (hb : b≠0) (hc : c≠0)
    (hab : a≠b) (hac : a≠c) (hbc : b≠c)
    (hab' : a+b≠0) (hac' : a+c≠0) (hbc' : b+c≠0)
    (x y z u v w : Bool)
    (he : (if x then a else 0)+(if y then b else 0)+(if z then c else 0)=
      (if u then a else 0)+(if v then b else 0)+(if w then c else 0)) :
    (x=u ∧ y=v ∧ z=w) ∨ (x≠u ∧ y≠v ∧ z≠w) := by
  cases x <;> cases y <;> cases z <;> cases u <;> cases v <;> cases w <;>
    norm_num at he ⊢
  all_goals
    first
    | apply ha; linear_combination he
    | apply ha; linear_combination -he
    | apply hb; linear_combination he
    | apply hb; linear_combination -he
    | apply hc; linear_combination he
    | apply hc; linear_combination -he
    | apply hab; linear_combination he
    | apply hab; linear_combination -he
    | apply hac; linear_combination he
    | apply hac; linear_combination -he
    | apply hbc; linear_combination he
    | apply hbc; linear_combination -he
    | apply hab'; linear_combination he
    | apply hab'; linear_combination -he
    | apply hac'; linear_combination he
    | apply hac'; linear_combination -he
    | apply hbc'; linear_combination he
    | apply hbc'; linear_combination -he
#print axioms triple_collision_complement
/-- At most one complementary pair can collide: normalize the first
bit to false in both representatives. Distinct representatives would
force one or two weights to cancel. -/
theorem triple_complement_collision_unique {F : Type*} [Field F]
    (a b c : F) (h2 : (2:F)≠0)
    (hb : b≠0) (hc : c≠0) (hbc : b≠c) (hbc' : b+c≠0)
    (x y u v : Bool)
    (h₁ : (if x then b else 0)+(if y then c else 0)=
      a+(if !x then b else 0)+(if !y then c else 0))
    (h₂ : (if u then b else 0)+(if v then c else 0)=
      a+(if !u then b else 0)+(if !v then c else 0)) :
    x=u ∧ y=v := by
  cases x <;> cases y <;> cases u <;> cases v <;> norm_num at h₁ h₂ ⊢
  all_goals
    first
    | apply hb; exact (mul_eq_zero.mp (show (2:F)*b=0 by linear_combination h₁-h₂)).resolve_left h2
    | apply hb; exact (mul_eq_zero.mp (show (2:F)*b=0 by linear_combination h₂-h₁)).resolve_left h2
    | apply hc; exact (mul_eq_zero.mp (show (2:F)*c=0 by linear_combination h₁-h₂)).resolve_left h2
    | apply hc; exact (mul_eq_zero.mp (show (2:F)*c=0 by linear_combination h₂-h₁)).resolve_left h2
    | apply hbc; apply sub_eq_zero.mp; exact (mul_eq_zero.mp (show (2:F)*(b-c)=0 by linear_combination h₁-h₂)).resolve_left h2
    | apply hbc; apply sub_eq_zero.mp; exact (mul_eq_zero.mp (show (2:F)*(b-c)=0 by linear_combination h₂-h₁)).resolve_left h2
    | apply hbc'; exact (mul_eq_zero.mp (show (2:F)*(b+c)=0 by linear_combination h₁-h₂)).resolve_left h2
    | apply hbc'; exact (mul_eq_zero.mp (show (2:F)*(b+c)=0 by linear_combination h₂-h₁)).resolve_left h2
#print axioms triple_complement_collision_unique
theorem rational_triple_factor (a b c : ℚ) (ha : a≠0) (hb : b≠0) (hc : c≠0) :
    1/a+1/b=1/c ↔ (a-c)*(b-c)=c^2 := by
  constructor <;> intro h
  · field_simp at h
    linear_combination -h
  · field_simp
    linear_combination -h
#print axioms rational_triple_factor
theorem triple_modular_exception :
    ((1:ZMod 11)⁻¹+(2:ZMod 11)⁻¹+(3:ZMod 11)⁻¹)=0 := by decide +kernel
theorem triple_rational_exception :
    (1:ℚ)/2=(1:ℚ)/3+1/6 := by norm_num
#print axioms triple_modular_exception
