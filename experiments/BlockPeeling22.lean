import Mathlib.Tactic
import SparseResidueMenu
open scoped BigOperators
namespace BlockPeeling22
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def D : ℕ := 77607213796072782293863037935883766647448772800
def base : ℕ := 77042992063240538466113949591354200380353792527
def start : Fin 22→ℕ := ![27,30,35,38,41,44,47,50,53,56,59,65,68,71,74,77,80,83,92,95,98,105]
def fixed : List ℕ := [24, 26, 29, 32, 34, 37, 40, 43, 46, 49, 52, 55, 58, 61, 62, 63, 64, 67, 70, 73, 76, 79, 82, 85, 87, 89, 91, 94, 97, 100, 102, 104, 107]
def w (i : Fin 22) : ℕ := D/start i-D/(start i+1)
def N (x : Fin 22→Bool) : ℕ := base+∑ i,if x i then w i else 0
theorem local13 : ∀ x3 x11 x15 : Bool, ((if x3 then 8 else 0)+(if x11 then 3 else 0)+(if x15 then 4 else 0))%13=3 → x3=false ∧ x11=true ∧ x15=false := by decide +kernel
theorem target13 (x : Fin 22→Bool) (h : N x=D) : (x 3)=false ∧ (x 11)=true ∧ (x 15)=false := by
  have hr := congrArg (fun n : ℕ=>n%13) h
  unfold N at hr
  rw [Nat.add_mod,SparseResidueMenu.row_zero_filter w 13 x] at hr
  have hs : (Finset.univ.filter fun i : Fin 22=>w i%13≠0)={3,11,15} := by decide +kernel
  rw [hs] at hr
  have hw3 : w 3%13=8 := by decide +kernel
  have hw11 : w 11%13=3 := by decide +kernel
  have hw15 : w 15%13=4 := by decide +kernel
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton,hw3,hw11,hw15] at hr
  have hb : base%13=10 := by decide +kernel
  have hd : D%13=0 := by decide +kernel
  rw [hb,hd] at hr
  exact local13 (x 3) (x 11) (x 15) (by omega)
theorem local11 : ∀ x5 x11 x15 x20 : Bool, ((if x5 then 4 else 0)+(if x11 then 1 else 0)+(if x15 then 7 else 0)+(if x20 then 8 else 0))%11=8 → ¬ (x11=true ∧ x15=false) := by decide +kernel
theorem target11 (x : Fin 22→Bool) (h : N x=D) : ¬ ((x 11)=true ∧ (x 15)=false) := by
  have hr := congrArg (fun n : ℕ=>n%11) h
  unfold N at hr
  rw [Nat.add_mod,SparseResidueMenu.row_zero_filter w 11 x] at hr
  have hs : (Finset.univ.filter fun i : Fin 22=>w i%11≠0)={5,11,15,20} := by decide +kernel
  rw [hs] at hr
  have hw5 : w 5%11=4 := by decide +kernel
  have hw11 : w 11%11=1 := by decide +kernel
  have hw15 : w 15%11=7 := by decide +kernel
  have hw20 : w 20%11=8 := by decide +kernel
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton,hw5,hw11,hw15,hw20] at hr
  have hb : base%11=3 := by decide +kernel
  have hd : D%11=0 := by decide +kernel
  rw [hb,hd] at hr
  exact local11 (x 5) (x 11) (x 15) (x 20) (by omega)
theorem no_target (x : Fin 22→Bool) : N x≠D := by
  intro h
  exact target11 x h (target13 x h).2
#print axioms no_target
def termSum (x : Fin 22→Bool) : ℚ :=
  (fixed.map fun d=>(1:ℚ)/d).sum +
  ∑ i : Fin 22,if x i then (1:ℚ)/(start i:ℕ) else 1/(start i+1:ℕ)
theorem base_exact :
    (D:ℚ)*((fixed.map fun d=>(1:ℚ)/d).sum +
       ∑ i : Fin 22,(1:ℚ)/(start i+1:ℕ))=(base:ℚ) := by decide +kernel
theorem change_exact : ∀ i : Fin 22,
    (D:ℚ)*((1:ℚ)/(start i:ℕ)-1/(start i+1:ℕ))=(w i:ℚ) := by decide +kernel
theorem mass_transfer (x : Fin 22→Bool) : (D:ℚ)*termSum x=(N x:ℚ) := by
  unfold termSum N
  rw [Nat.cast_add,Nat.cast_sum]
  simp only [Nat.cast_ite,Nat.cast_zero]
  have ht (i : Fin 22) :
      (if x i then (1:ℚ)/(start i:ℕ) else 1/(start i+1:ℕ)) =
      (1:ℚ)/(start i+1:ℕ) +
      (if x i then (1:ℚ)/(start i:ℕ)-1/(start i+1:ℕ) else 0) := by
    split_ifs <;> ring
  have hs : (∑ i : Fin 22,if x i then (1:ℚ)/(start i:ℕ) else 1/(start i+1:ℕ)) =
      (∑ i : Fin 22,(1:ℚ)/(start i+1:ℕ))+
      ∑ i : Fin 22,if x i then (1:ℚ)/(start i:ℕ)-1/(start i+1:ℕ) else 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _=>ht i)
  rw [hs,←add_assoc,mul_add,base_exact,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  by_cases hx : x i=true
  · simpa only [hx,ite_true] using change_exact i
  · simp [hx]
theorem exact_exclusion (x : Fin 22→Bool) : termSum x≠1 := by
  intro h
  have he:=mass_transfer x
  rw [h,mul_one] at he
  exact no_target x (by exact_mod_cast he.symm)


#print axioms exact_exclusion
end BlockPeeling22
