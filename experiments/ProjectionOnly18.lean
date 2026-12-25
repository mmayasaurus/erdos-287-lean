import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.ModEq
import SparseResidueMenu
open scoped BigOperators
namespace ProjectionOnly18
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
def D : ℕ := 8076030954443701744994070304101969600
def base : ℕ := 8068117782379415900410456224374382874
def start : Fin 18→ℕ := ![21,24,27,30,33,36,39,42,45,48,51,54,64,67,70,73,76,79]
def fixed : List ℕ := [20,23,26,29,32,35,38,41,44,47,50,53,56,58,60,61,62,63,66,69,72,75,78,81,82,83,84]
def w (i : Fin 18) : ℕ := D/start i-D/(start i+1)
def N (x : Fin 18→Bool) : ℕ := base+∑ i,if x i then w i else 0
def r49 (x : Fin 6→Bool) : ℕ := (∑ i,if x i then (![35,35,42,34,35,35] : Fin 6→ℕ) i else 0)%49
def r11 (x : Fin 4→Bool) : ℕ := (∑ i,if x i then (![9,5,8,1] : Fin 4→ℕ) i else 0)%11
theorem every49_unary : ∀ i : Fin 6, i≠3 → ∀ b : Bool,∃ x : Fin 6→Bool,r49 x=27 ∧ x i=b ∧ x 3=true := by decide +kernel
theorem every11_unary : ∀ i : Fin 4, i≠1 → ∀ b : Bool,∃ x : Fin 4→Bool,r11 x=9 ∧ x i=b ∧ x 1=false := by decide +kernel
theorem private49_forced : ∀ x : Fin 6→Bool,r49 x=27 → x 3=true := by decide +kernel
theorem private11_forced : ∀ x : Fin 4→Bool,r11 x=9 → x 1=false := by decide +kernel
theorem row49_eq : ∀ a b c d e f : Bool,
    ((if a then 35 else 0)+(if b then 35 else 0)+(if c then 42 else 0)+
      (if d then 34 else 0)+(if e then 35 else 0)+(if f then 35 else 0))%49=27 → a=f := by decide +kernel
theorem row11_ne : ∀ a b c d : Bool,
    ((if a then 9 else 0)+(if b then 5 else 0)+(if c then 8 else 0)+(if d then 1 else 0))%11=9 → a≠d := by decide +kernel

theorem no_target (x : Fin 18→Bool) : N x≠D := by
  intro h
  have h49 := congrArg (fun n : ℕ=>n%49) h
  have h11 := congrArg (fun n : ℕ=>n%11) h
  unfold N at h49 h11
  rw [Nat.add_mod,SparseResidueMenu.row_zero_filter w 49 x] at h49
  rw [Nat.add_mod,SparseResidueMenu.row_zero_filter w 11 x] at h11
  have s49 : (Finset.univ.filter fun i : Fin 18=>w i%49≠0)={0,2,7,9,14,16} := by decide +kernel
  have s11 : (Finset.univ.filter fun i : Fin 18=>w i%11≠0)={0,4,11,16} := by decide +kernel
  rw [s49] at h49
  rw [s11] at h11
  have w0 : w 0%49=35 := by decide +kernel
  have w2 : w 2%49=35 := by decide +kernel
  have w7 : w 7%49=42 := by decide +kernel
  have w9 : w 9%49=34 := by decide +kernel
  have w14 : w 14%49=35 := by decide +kernel
  have w16 : w 16%49=35 := by decide +kernel
  have w0' : w 0%11=9 := by decide +kernel
  have w4' : w 4%11=5 := by decide +kernel
  have w11' : w 11%11=8 := by decide +kernel
  have w16' : w 16%11=1 := by decide +kernel
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton,w0,w2,w7,w9,w14,w16] at h49
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton,w0',w4',w11',w16'] at h11
  have hb49 : base%49=22 := by decide +kernel
  have hD49 : D%49=0 := by decide +kernel
  have hb11 : base%11=2 := by decide +kernel
  have hD11 : D%11=0 := by decide +kernel
  rw [hb49,hD49] at h49
  rw [hb11,hD11] at h11
  have ha := row49_eq (x 0) (x 2) (x 7) (x 9) (x 14) (x 16) (by omega)
  have hb := row11_ne (x 0) (x 4) (x 11) (x 16) (by omega)
  exact hb ha

def termSum (x : Fin 18→Bool) : ℚ :=
    (fixed.map fun d=>(1:ℚ)/d).sum +
    ∑ i : Fin 18, if x i then (1:ℚ)/(start i:ℕ) else 1/(start i+1:ℕ)

theorem base_exact :
    (D:ℚ)*((fixed.map fun d=>(1:ℚ)/d).sum +
       ∑ i : Fin 18,(1:ℚ)/(start i+1:ℕ))=(base:ℚ) := by decide +kernel
theorem change_exact : ∀ i : Fin 18,
    (D:ℚ)*((1:ℚ)/(start i:ℕ)-1/(start i+1:ℕ))=(w i:ℚ) := by decide +kernel

theorem mass_transfer (x : Fin 18→Bool) : (D:ℚ)*termSum x=(N x:ℚ) := by
  unfold termSum N
  rw [Nat.cast_add,Nat.cast_sum]
  simp only [Nat.cast_ite,Nat.cast_zero]
  have ht (i : Fin 18) :
      (if x i then (1:ℚ)/(start i:ℕ) else 1/(start i+1:ℕ)) =
      (1:ℚ)/(start i+1:ℕ) +
      (if x i then (1:ℚ)/(start i:ℕ)-1/(start i+1:ℕ) else 0) := by
    split_ifs <;> ring
  have hs : (∑ i : Fin 18,if x i then (1:ℚ)/(start i:ℕ) else 1/(start i+1:ℕ)) =
      (∑ i : Fin 18,(1:ℚ)/(start i+1:ℕ))+
      ∑ i : Fin 18,if x i then (1:ℚ)/(start i:ℕ)-1/(start i+1:ℕ) else 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _=>ht i)
  rw [hs,←add_assoc,mul_add,base_exact,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  by_cases hx : x i=true
  · simpa only [hx,ite_true] using change_exact i
  · simp [hx]

theorem exact_exclusion (x : Fin 18→Bool) : termSum x≠1 := by
  intro h
  have he:=mass_transfer x
  rw [h,mul_one] at he
  exact no_target x (by exact_mod_cast he.symm)

#print axioms every49_unary
#print axioms every11_unary
#print axioms exact_exclusion
end ProjectionOnly18
