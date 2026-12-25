import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.ModEq
import SparseResidueMenu
open scoped BigOperators
namespace ProjectedRow24
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
def D : ℕ := 69720375229712477164533808935312303556800
def base : ℕ := 69065941862637723115295690272074410220680
def start (i : Fin 25) : ℕ := 25+3*i.val
def w (i : Fin 25) : ℕ := if i=5 then 0 else D/start i-D/(start i+1)
def N (x : Fin 25→Bool) : ℕ := base+∑ i,if x i then w i else 0

theorem mod16_masks : ∀ a b c d e : Bool,
    ((if a then 10 else 0)+(if b then 8 else 0)+(if c then 3 else 0)+
      (if d then 4 else 0)+(if e then 8 else 0))%16=8 →
      (b=true ∧ e=false)∨(b=false ∧ e=true) := by decide +kernel

theorem mod11_masks : ∀ a b c d : Bool,
    ((if a then 2 else 0)+(if b then 5 else 0)+(if c then 9 else 0)+(if d then 10 else 0))%11=0 →
      b=false ∧ d=false := by decide +kernel

theorem row_eq (x : Fin 25→Bool) (p : ℕ) :
    (∑ i,if x i then w i else 0)%p =
    (∑ i∈Finset.univ.filter (fun i=>w i%p≠0),if x i then w i%p else 0)%p :=
  SparseResidueMenu.row_zero_filter w p x

theorem no_target (x : Fin 25→Bool) : N x≠D := by
  intro h
  have h16 := congrArg (fun n : ℕ=>n%16) h
  have h11 := congrArg (fun n : ℕ=>n%11) h
  unfold N at h16 h11
  rw [Nat.add_mod, row_eq] at h16 h11
  have s16 : (Finset.univ.filter fun i : Fin 25=>w i%16≠0)={2,10,13,18,21} := by decide +kernel
  have s11 : (Finset.univ.filter fun i : Fin 25=>w i%11≠0)={6,10,17,21} := by decide +kernel
  rw [s16] at h16
  rw [s11] at h11
  have w2 : w 2%16=10 := by decide +kernel
  have w10 : w 10%16=8 := by decide +kernel
  have w13 : w 13%16=3 := by decide +kernel
  have w18 : w 18%16=4 := by decide +kernel
  have w21 : w 21%16=8 := by decide +kernel
  have w6' : w 6%11=2 := by decide +kernel
  have w10' : w 10%11=5 := by decide +kernel
  have w17' : w 17%11=9 := by decide +kernel
  have w21' : w 21%11=10 := by decide +kernel
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton,w2,w10,w13,w18,w21] at h16
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton,w6',w10',w17',w21'] at h11
  have hb16 : base%16=8 := by decide +kernel
  have hD16 : D%16=0 := by decide +kernel
  have hb11 : base%11=0 := by decide +kernel
  have hD11 : D%11=0 := by decide +kernel
  rw [hb16,hD16] at h16
  rw [hb11,hD11] at h11
  have ha := mod16_masks (x 2) (x 10) (x 13) (x 18) (x 21) (by omega)
  have hb := mod11_masks (x 6) (x 10) (x 17) (x 21) (by omega)
  rcases ha with ha|ha
  · exact Bool.noConfusion (ha.1.symm.trans hb.1)
  · exact Bool.noConfusion (ha.2.symm.trans hb.2)

/-- Every independent-switch list has the same anchors,
the pair 40,41 doubled, and one element of every other pair. -/
def termSum (x : Fin 25→Bool) : ℚ :=
    (∑ i : Fin 26, (1:ℚ)/(24+3*i.val:ℕ)) +
    ∑ i : Fin 25, if i=5 then (1:ℚ)/(start i:ℕ)+1/(start i+1:ℕ)
      else if x i then (1:ℚ)/(start i:ℕ) else 1/(start i+1:ℕ)

theorem base_exact :
    (D:ℚ)*((∑ i : Fin 26, (1:ℚ)/(24+3*i.val:ℕ))+
      ∑ i : Fin 25, if i=5 then (1:ℚ)/(start i:ℕ)+1/(start i+1:ℕ)
        else (1:ℚ)/(start i+1:ℕ)) = (base:ℚ) := by decide +kernel

theorem change_exact : ∀ i : Fin 25,
    (D:ℚ)*(if i=5 then 0 else (1:ℚ)/(start i:ℕ)-1/(start i+1:ℕ))=(w i:ℚ) := by decide +kernel

theorem mass_transfer (x : Fin 25→Bool) : (D:ℚ)*termSum x=(N x:ℚ) := by
  unfold termSum N
  rw [Nat.cast_add,Nat.cast_sum]
  simp only [Nat.cast_ite, Nat.cast_zero]
  have ht (i : Fin 25) :
      (if i=5 then (1:ℚ)/(start i:ℕ)+1/(start i+1:ℕ)
      else if x i then (1:ℚ)/(start i:ℕ) else 1/(start i+1:ℕ)) =
      (if i=5 then (1:ℚ)/(start i:ℕ)+1/(start i+1:ℕ) else (1:ℚ)/(start i+1:ℕ)) +
      (if x i then (if i=5 then 0 else (1:ℚ)/(start i:ℕ)-1/(start i+1:ℕ)) else 0) := by
    split_ifs <;> ring
  have hsum :
      (∑ i : Fin 25, if i=5 then (1:ℚ)/(start i:ℕ)+1/(start i+1:ℕ)
      else if x i then (1:ℚ)/(start i:ℕ) else 1/(start i+1:ℕ)) =
      (∑ i : Fin 25, if i=5 then (1:ℚ)/(start i:ℕ)+1/(start i+1:ℕ)
      else (1:ℚ)/(start i+1:ℕ)) +
      ∑ i : Fin 25, if x i then (if i=5 then 0 else (1:ℚ)/(start i:ℕ)-1/(start i+1:ℕ)) else 0 := by
    rw [←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _=>ht i)
  rw [hsum,←add_assoc]
  rw [mul_add,base_exact,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  by_cases hx : x i=true
  · simpa only [hx,if_true] using change_exact i
  · simp [hx]

theorem exact_exclusion (x : Fin 25→Bool) : termSum x≠1 := by
  intro h
  have he := mass_transfer x
  rw [h,mul_one] at he
  exact no_target x (by exact_mod_cast he.symm)

#print axioms exact_exclusion
#print axioms no_target
end ProjectedRow24
