import Mathlib.Tactic
import SparseResidueMenu
open scoped BigOperators
namespace PairwiseBlindRow
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

def c (b : Bool) : ℕ := if b then 1 else 0
def sumA (x : Fin 6→Bool) := c (x 0)+c (x 5)
def sumB (x : Fin 6→Bool) := c (x 1)+c (x 4)
def sumC (x : Fin 6→Bool) := c (x 2)+c (x 3)
def row (x : Fin 6→Bool) : ℕ := (5*sumA x+4*sumB x+2*sumC x)%11
theorem equal_counts : ∀ x : Fin 6→Bool,row x=0 ↔ sumA x=sumB x ∧ sumB x=sumC x := by decide +kernel
theorem every_pair : ∀ i j : Fin 6,i≠j→∀ a b : Bool,∃ x : Fin 6→Bool,row x=0∧x i=a∧x j=b := by decide +kernel
theorem parity_relation : ∀ x : Fin 6→Bool,row x=0→
    (sumA x+sumB x)%2=0 ∧ (sumB x+sumC x)%2=0 := by decide +kernel

def D : ℕ := 714767160649425533753019601370148332987950427175736682449637313291352545788932249228708676150749012350882756195668656127604138084676195595387734383342965218559899751520005021704869702012604876335648000
def base : ℕ := 714417533445770090033268385147127120191791866054802789138206839328629602231511605522580128355595077126167237146400936424442957538393321756881406743933053660664132228454990596828878471250943019148382535
def start (i : Fin 29) : ℕ := 136+3*i.val
def w (i : Fin 29) : ℕ := D/start i-D/(start i+1)
def N (x : Fin 29→Bool) : ℕ := base+∑ i,if x i then w i else 0
def mask (x : Fin 29→Bool) : Fin 6→Bool := fun j=>x ((![2,6,13,17,24,28] : Fin 6→Fin 29) j)

theorem target_row (x : Fin 29→Bool) (h : N x=D) : row (mask x)=0 := by
  have hr := congrArg (fun n : ℕ=>n%11) h
  unfold N at hr
  rw [Nat.add_mod,SparseResidueMenu.row_zero_filter w 11 x] at hr
  have hs : (Finset.univ.filter fun i : Fin 29=>w i%11≠0)={2,6,13,17,24,28} := by decide +kernel
  rw [hs] at hr
  have w2 : w 2%11=7 := by decide +kernel
  have w6 : w 6%11=10 := by decide +kernel
  have w13 : w 13%11=5 := by decide +kernel
  have w17 : w 17%11=5 := by decide +kernel
  have w24 : w 24%11=10 := by decide +kernel
  have w28 : w 28%11=7 := by decide +kernel
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton,w2,w6,w13,w17,w24,w28] at hr
  have hb : base%11=0 := by decide +kernel
  have hd : D%11=0 := by decide +kernel
  rw [hb,hd] at hr
  have aux : ∀ a b c' d e f : Bool,
      ((if a then 7 else 0)+(if b then 10 else 0)+(if c' then 5 else 0)+
        (if d then 5 else 0)+(if e then 10 else 0)+(if f then 7 else 0))%11=0 →
      row ![a,b,c',d,e,f]=0 := by decide +kernel
  have ha := aux (x 2) (x 6) (x 13) (x 17) (x 24) (x 28) (by omega)
  have he : mask x = ![x 2,x 6,x 13,x 17,x 24,x 28] := by
    funext i
    fin_cases i <;> rfl
  rwa [he]

theorem actual_target_parities (x : Fin 29→Bool) (h : N x=D) :
    (sumA (mask x)+sumB (mask x))%2=0 ∧
    (sumB (mask x)+sumC (mask x))%2=0 := parity_relation _ (target_row x h)

def fixed : List ℕ :=
    (List.range 30).map (fun j=>135+3*j) ++
      (List.range' 223 242).filter (fun d=>d%11≠0 && d≠224 && d≠349)
def termSum (x : Fin 29→Bool) : ℚ :=
    (fixed.map fun d=>(1:ℚ)/d).sum +
    ∑ i : Fin 29,if x i then (1:ℚ)/(start i:ℕ) else 1/(start i+1:ℕ)
theorem base_exact :
    (D:ℚ)*((fixed.map fun d=>(1:ℚ)/d).sum +
       ∑ i : Fin 29,(1:ℚ)/(start i+1:ℕ))=(base:ℚ) := by decide +kernel
theorem change_exact : ∀ i : Fin 29,
    (D:ℚ)*((1:ℚ)/(start i:ℕ)-1/(start i+1:ℕ))=(w i:ℚ) := by decide +kernel
theorem mass_transfer (x : Fin 29→Bool) : (D:ℚ)*termSum x=(N x:ℚ) := by
  unfold termSum N
  rw [Nat.cast_add,Nat.cast_sum]
  simp only [Nat.cast_ite,Nat.cast_zero]
  have ht (i : Fin 29) :
      (if x i then (1:ℚ)/(start i:ℕ) else 1/(start i+1:ℕ)) =
      (1:ℚ)/(start i+1:ℕ) +
      (if x i then (1:ℚ)/(start i:ℕ)-1/(start i+1:ℕ) else 0) := by
    split_ifs <;> ring
  have hs : (∑ i : Fin 29,if x i then (1:ℚ)/(start i:ℕ) else 1/(start i+1:ℕ)) =
      (∑ i : Fin 29,(1:ℚ)/(start i+1:ℕ))+
      ∑ i : Fin 29,if x i then (1:ℚ)/(start i:ℕ)-1/(start i+1:ℕ) else 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _=>ht i)
  rw [hs,←add_assoc,mul_add,base_exact,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  by_cases hx : x i=true
  · simpa only [hx,ite_true] using change_exact i
  · simp [hx]
theorem actual_reciprocal_parities (x : Fin 29→Bool) (h : termSum x=1) :
    (sumA (mask x)+sumB (mask x))%2=0 ∧
    (sumB (mask x)+sumC (mask x))%2=0 := by
  have he := mass_transfer x
  rw [h,mul_one] at he
  exact actual_target_parities x (by exact_mod_cast he.symm)

/-- Every assignment on the six active sites leaves the mass
target in the relaxed envelope of the remaining 23 switches. -/
def isActive (i : Fin 29) : Bool := [2,6,13,17,24,28].contains i.val
def selectedActive (x : Fin 6→Bool) : ℕ :=
    ∑ j : Fin 6, if x j then w ((![2,6,13,17,24,28] : Fin 6→Fin 29) j) else 0
def remainingWeight : ℕ := ∑ i : Fin 29,if isActive i then 0 else w i
theorem all_active_masks_bracket : ∀ x : Fin 6→Bool,
    base+selectedActive x<D ∧ D<base+selectedActive x+remainingWeight := by decide +kernel
#print axioms all_active_masks_bracket
#print axioms actual_reciprocal_parities
#print axioms every_pair
#print axioms equal_counts
#print axioms actual_target_parities
end PairwiseBlindRow
