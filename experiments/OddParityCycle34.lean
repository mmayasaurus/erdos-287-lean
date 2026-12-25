import Mathlib.Tactic
import SparseResidueMenu
import ParityCertificates
open scoped BigOperators
namespace OddParityCycle34
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
def D : ℕ := 3203148300336176934962225892573533565278968596048507174063660957360528000
def base : ℕ := 3199926225534124549063293457153170504305490598827812208312843690050769950
def start : Fin 34→ℕ := ![39,42,45,48,54,57,60,63,66,69,74,77,80,83,90,93,100,103,106,112,115,118,125,132,135,138,141,144,147,150,153,156,159,166]
def fixed : List ℕ := [38,41,44,47,50,51,52,53,56,59,62,65,68,71,73,76,79,82,85,87,89,92,95,97,99,102,105,108,109,110,111,114,117,120,122,124,127,129,131,134,137,140,143,146,149,152,155,158,161,163,165,168]
def w (i : Fin 34) : ℕ := D/start i-D/(start i+1)
def N (x : Fin 34→Bool) : ℕ := base+∑ i,if x i then w i else 0
theorem parity27 : ∀ x2 x4 x7 x12 x14 x22 x24 x27 x30 : Bool,((if x2 then 9 else 0)+(if x4 then 21 else 0)+(if x7 then 18 else 0)+(if x12 then 22 else 0)+(if x14 then 18 else 0)+(if x22 then 18 else 0)+(if x24 then 3 else 0)+(if x27 then 18 else 0)+(if x30 then 9 else 0))%27=16 → x4≠x24 := by decide +kernel
def row27 (x : Fin 9→Bool) : ℕ := (∑ i,if x i then (![9,21,18,22,18,18,3,18,9] : Fin 9→ℕ) i else 0)%27
theorem unary27_4 : ∀ b : Bool,∃ x : Fin 9→Bool,row27 x=16 ∧ x 1=b := by decide +kernel
theorem unary27_24 : ∀ b : Bool,∃ x : Fin 9→Bool,row27 x=16 ∧ x 6=b := by decide +kernel
theorem unary27_30 : ∀ b : Bool,∃ x : Fin 9→Bool,row27 x=16 ∧ x 8=b := by decide +kernel
theorem target27 (x : Fin 34→Bool) (h : N x=D) : x 4≠x 24 := by
  have hr := congrArg (fun n : ℕ=>n%27) h
  unfold N at hr
  rw [Nat.add_mod,SparseResidueMenu.row_zero_filter w 27 x] at hr
  have hs : (Finset.univ.filter fun i : Fin 34=>w i%27≠0)={2,4,7,12,14,22,24,27,30} := by decide +kernel
  rw [hs] at hr
  have hw2 : w 2%27=9 := by decide +kernel
  have hw4 : w 4%27=21 := by decide +kernel
  have hw7 : w 7%27=18 := by decide +kernel
  have hw12 : w 12%27=22 := by decide +kernel
  have hw14 : w 14%27=18 := by decide +kernel
  have hw22 : w 22%27=18 := by decide +kernel
  have hw24 : w 24%27=3 := by decide +kernel
  have hw27 : w 27%27=18 := by decide +kernel
  have hw30 : w 30%27=9 := by decide +kernel
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton,hw2,hw4,hw7,hw12,hw14,hw22,hw24,hw27,hw30] at hr
  have hb : base%27=11 := by decide +kernel
  have hd : D%27=0 := by decide +kernel
  rw [hb,hd] at hr
  exact parity27 (x 2) (x 4) (x 7) (x 12) (x 14) (x 22) (x 24) (x 27) (x 30) (by omega)
theorem parity121 : ∀ x4 x8 x11 x23 x30 : Bool,((if x4 then 110 else 0)+(if x8 then 110 else 0)+(if x11 then 77 else 0)+(if x23 then 55 else 0)+(if x30 then 22 else 0))%121=99 → x4≠x30 := by decide +kernel
def row121 (x : Fin 5→Bool) : ℕ := (∑ i,if x i then (![110,110,77,55,22] : Fin 5→ℕ) i else 0)%121
theorem unary121_4 : ∀ b : Bool,∃ x : Fin 5→Bool,row121 x=99 ∧ x 0=b := by decide +kernel
theorem unary121_30 : ∀ b : Bool,∃ x : Fin 5→Bool,row121 x=99 ∧ x 4=b := by decide +kernel
theorem target121 (x : Fin 34→Bool) (h : N x=D) : x 4≠x 30 := by
  have hr := congrArg (fun n : ℕ=>n%121) h
  unfold N at hr
  rw [Nat.add_mod,SparseResidueMenu.row_zero_filter w 121 x] at hr
  have hs : (Finset.univ.filter fun i : Fin 34=>w i%121≠0)={4,8,11,23,30} := by decide +kernel
  rw [hs] at hr
  have hw4 : w 4%121=110 := by decide +kernel
  have hw8 : w 8%121=110 := by decide +kernel
  have hw11 : w 11%121=77 := by decide +kernel
  have hw23 : w 23%121=55 := by decide +kernel
  have hw30 : w 30%121=22 := by decide +kernel
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton,hw4,hw8,hw11,hw23,hw30] at hr
  have hb : base%121=22 := by decide +kernel
  have hd : D%121=0 := by decide +kernel
  rw [hb,hd] at hr
  exact parity121 (x 4) (x 8) (x 11) (x 23) (x 30) (by omega)
theorem parity17 : ∀ x21 x24 x30 : Bool,((if x21 then 11 else 0)+(if x24 then 16 else 0)+(if x30 then 16 else 0))%17=16 → x24≠x30 := by decide +kernel
def row17 (x : Fin 3→Bool) : ℕ := (∑ i,if x i then (![11,16,16] : Fin 3→ℕ) i else 0)%17
theorem unary17_24 : ∀ b : Bool,∃ x : Fin 3→Bool,row17 x=16 ∧ x 1=b := by decide +kernel
theorem unary17_30 : ∀ b : Bool,∃ x : Fin 3→Bool,row17 x=16 ∧ x 2=b := by decide +kernel
theorem target17 (x : Fin 34→Bool) (h : N x=D) : x 24≠x 30 := by
  have hr := congrArg (fun n : ℕ=>n%17) h
  unfold N at hr
  rw [Nat.add_mod,SparseResidueMenu.row_zero_filter w 17 x] at hr
  have hs : (Finset.univ.filter fun i : Fin 34=>w i%17≠0)={21,24,30} := by decide +kernel
  rw [hs] at hr
  have hw21 : w 21%17=11 := by decide +kernel
  have hw24 : w 24%17=16 := by decide +kernel
  have hw30 : w 30%17=16 := by decide +kernel
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton,hw21,hw24,hw30] at hr
  have hb : base%17=1 := by decide +kernel
  have hd : D%17=0 := by decide +kernel
  rw [hb,hd] at hr
  exact parity17 (x 21) (x 24) (x 30) (by omega)
theorem bool_odd_cycle : ∀ a b c : Bool, a≠b → a≠c → b≠c → False := by decide +kernel
theorem no_target (x : Fin 34→Bool) : N x≠D := by
  intro h
  exact bool_odd_cycle (x 4) (x 24) (x 30) (target27 x h) (target121 x h) (target17 x h)

def termSum (x : Fin 34→Bool) : ℚ :=
  (fixed.map fun d=>(1:ℚ)/d).sum +
  ∑ i : Fin 34,if x i then (1:ℚ)/(start i:ℕ) else 1/(start i+1:ℕ)
theorem base_exact :
    (D:ℚ)*((fixed.map fun d=>(1:ℚ)/d).sum +
       ∑ i : Fin 34,(1:ℚ)/(start i+1:ℕ))=(base:ℚ) := by decide +kernel
theorem change_exact : ∀ i : Fin 34,
    (D:ℚ)*((1:ℚ)/(start i:ℕ)-1/(start i+1:ℕ))=(w i:ℚ) := by decide +kernel
theorem mass_transfer (x : Fin 34→Bool) : (D:ℚ)*termSum x=(N x:ℚ) := by
  unfold termSum N
  rw [Nat.cast_add,Nat.cast_sum]
  simp only [Nat.cast_ite,Nat.cast_zero]
  have ht (i : Fin 34) :
      (if x i then (1:ℚ)/(start i:ℕ) else 1/(start i+1:ℕ)) =
      (1:ℚ)/(start i+1:ℕ) +
      (if x i then (1:ℚ)/(start i:ℕ)-1/(start i+1:ℕ) else 0) := by
    split_ifs <;> ring
  have hs : (∑ i : Fin 34,if x i then (1:ℚ)/(start i:ℕ) else 1/(start i+1:ℕ)) =
      (∑ i : Fin 34,(1:ℚ)/(start i+1:ℕ))+
      ∑ i : Fin 34,if x i then (1:ℚ)/(start i:ℕ)-1/(start i+1:ℕ) else 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _=>ht i)
  rw [hs,←add_assoc,mul_add,base_exact,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  by_cases hx : x i=true
  · simpa only [hx,ite_true] using change_exact i
  · simp [hx]
theorem exact_exclusion (x : Fin 34→Bool) : termSum x≠1 := by
  intro h
  have he:=mass_transfer x
  rw [h,mul_one] at he
  exact no_target x (by exact_mod_cast he.symm)
/-- Actual three-row certificate expressed as a sum over F₂. -/
def weights : Fin 3→Fin 34→ZMod 2 := fun j i=>
  if j=0 then if i=4∨i=24 then 1 else 0
  else if j=1 then if i=4∨i=30 then 1 else 0
  else if i=24∨i=30 then 1 else 0
theorem cancelled_columns : ∀ i : Fin 34, (∑ j : Fin 3,weights j i)=0 := by decide +kernel
theorem odd_rhs : (∑ _ : Fin 3,(1:ZMod 2))=1 := by decide +kernel

theorem certificate_no_target (x : Fin 34→Bool) : N x≠D := by
  intro h
  have he : ∀ a b : Bool,a≠b→(if a then (1:ZMod 2) else 0)+(if b then 1 else 0)=1 := by decide +kernel
  let y := fun i : Fin 34=>if x i then (1:ZMod 2) else 0
  have hx : ∀ j : Fin 3,ParityCertificates.eval (weights j) y=1 := by
    intro j
    fin_cases j
    · have hs : (∑ i : Fin 34,weights 0 i*y i) = y 4+y 24 := by
        rw [←Finset.sum_subset (show ({4,24}:Finset (Fin 34))⊆Finset.univ from Finset.subset_univ _)]
        · simp (disch := decide) [weights]
        · intro i hi hni
          have h0 : i≠4 := by intro he; subst i; exact hni (by decide)
          have h1 : i≠24 := by intro he; subst i; exact hni (by decide)
          simp [weights,h0,h1]
      exact hs.trans (he _ _ (target27 x h))
    · have hs : (∑ i : Fin 34,weights 1 i*y i) = y 4+y 30 := by
        rw [←Finset.sum_subset (show ({4,30}:Finset (Fin 34))⊆Finset.univ from Finset.subset_univ _)]
        · simp (disch := decide) [weights]
        · intro i hi hni
          have h0 : i≠4 := by intro he; subst i; exact hni (by decide)
          have h1 : i≠30 := by intro he; subst i; exact hni (by decide)
          simp [weights,h0,h1]
      exact hs.trans (he _ _ (target121 x h))
    · have hs : (∑ i : Fin 34,weights 2 i*y i) = y 24+y 30 := by
        rw [←Finset.sum_subset (show ({24,30}:Finset (Fin 34))⊆Finset.univ from Finset.subset_univ _)]
        · simp (disch := decide) [weights]
        · intro i hi hni
          have h0 : i≠24 := by intro he; subst i; exact hni (by decide)
          have h1 : i≠30 := by intro he; subst i; exact hni (by decide)
          simp [weights,h0,h1]
      exact hs.trans (he _ _ (target17 x h))
  exact ParityCertificates.parity_certificate weights (fun _=>1) cancelled_columns odd_rhs ⟨y,hx⟩

/-- The two rows have a joint witness whenever their single common
coordinate takes the same value. These concrete witnesses establish
pairwise compatibility without a 2^34 search. -/
def idx27 : Fin 9→Fin 34 := ![2,4,7,12,14,22,24,27,30]
def idx121 : Fin 5→Fin 34 := ![4,8,11,23,30]
def idx17 : Fin 3→Fin 34 := ![21,24,30]

theorem pairwise_witness27_121 :
    ∃ x : Fin 9→Bool,∃ y : Fin 5→Bool,row27 x=16 ∧ row121 y=99 ∧
      x 1=y 0 ∧ x 8=y 4 := by decide +kernel
theorem pairwise_witness27_17 :
    ∃ x : Fin 9→Bool,∃ y : Fin 3→Bool,row27 x=16 ∧ row17 y=16 ∧
      x 6=y 1 ∧ x 8=y 2 := by decide +kernel
theorem pairwise_witness121_17 :
    ∃ x : Fin 5→Bool,∃ y : Fin 3→Bool,row121 x=99 ∧ row17 y=16 ∧
      x 4=y 2 := by decide +kernel
#print axioms pairwise_witness27_121
#print axioms pairwise_witness27_17
#print axioms pairwise_witness121_17
#print axioms certificate_no_target
#print axioms exact_exclusion
#print axioms unary121_4
#print axioms unary27_24
#print axioms unary17_30
end OddParityCycle34
