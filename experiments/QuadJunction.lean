import QuadJunctionData
import SparseResidueMenu
open scoped BigOperators
namespace QuadJunction
open QuadJunctionData
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def N (x : Fin 20→Bool) : ℕ := base+∑ i,if x i then w i else 0
theorem local25 : ∀ x1 x3 x5 x8 x10 x13 x16 x18 : Bool, ((if x1 then 10 else 0)+(if x3 then 20 else 0)+(if x5 then 15 else 0)+(if x8 then 5 else 0)+(if x10 then 5 else 0)+(if x13 then 14 else 0)+(if x16 then 5 else 0)+(if x18 then 2 else 0))%25=2 → ¬ (x3=true ∧ x5=false ∧ x10=true ∧ x16=true) := by decide +kernel
theorem target25 (x : Fin 20→Bool) (h : N x=D) : ¬ ((x 3)=true ∧ (x 5)=false ∧ (x 10)=true ∧ (x 16)=true) := by
  have hr := congrArg (fun n : ℕ=>n%25) h
  unfold N at hr
  rw [Nat.add_mod,SparseResidueMenu.row_zero_filter w 25 x] at hr
  have hs : (Finset.univ.filter fun i : Fin 20=>w i%25≠0)={1,3,5,8,10,13,16,18} := by decide +kernel
  rw [hs] at hr
  have hw1 : w 1%25=10 := by decide +kernel
  have hw3 : w 3%25=20 := by decide +kernel
  have hw5 : w 5%25=15 := by decide +kernel
  have hw8 : w 8%25=5 := by decide +kernel
  have hw10 : w 10%25=5 := by decide +kernel
  have hw13 : w 13%25=14 := by decide +kernel
  have hw16 : w 16%25=5 := by decide +kernel
  have hw18 : w 18%25=2 := by decide +kernel
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton,hw1,hw3,hw5,hw8,hw10,hw13,hw16,hw18] at hr
  have hb : base%25=23 := by decide +kernel
  have hd : D%25=0 := by decide +kernel
  rw [hb,hd] at hr
  exact local25 (x 1) (x 3) (x 5) (x 8) (x 10) (x 13) (x 16) (x 18) (by omega)
theorem local49 : ∀ x3 x7 x9 x14 x16 : Bool, ((if x3 then 42 else 0)+(if x7 then 14 else 0)+(if x9 then 42 else 0)+(if x14 then 28 else 0)+(if x16 then 14 else 0))%49=28 → x14=true → x16=true → x3=true := by decide +kernel
theorem target49 (x : Fin 20→Bool) (h : N x=D) : (x 14)=true → (x 16)=true → (x 3)=true := by
  have hr := congrArg (fun n : ℕ=>n%49) h
  unfold N at hr
  rw [Nat.add_mod,SparseResidueMenu.row_zero_filter w 49 x] at hr
  have hs : (Finset.univ.filter fun i : Fin 20=>w i%49≠0)={3,7,9,14,16} := by decide +kernel
  rw [hs] at hr
  have hw3 : w 3%49=42 := by decide +kernel
  have hw7 : w 7%49=14 := by decide +kernel
  have hw9 : w 9%49=42 := by decide +kernel
  have hw14 : w 14%49=28 := by decide +kernel
  have hw16 : w 16%49=14 := by decide +kernel
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton,hw3,hw7,hw9,hw14,hw16] at hr
  have hb : base%49=21 := by decide +kernel
  have hd : D%49=0 := by decide +kernel
  rw [hb,hd] at hr
  exact local49 (x 3) (x 7) (x 9) (x 14) (x 16) (by omega)
theorem local11 : ∀ x2 x5 x10 x14 x15 : Bool, ((if x2 then 9 else 0)+(if x5 then 7 else 0)+(if x10 then 10 else 0)+(if x14 then 4 else 0)+(if x15 then 2 else 0))%11=3 → x5=false ∧ x10=true ∧ x14=true := by decide +kernel
theorem target11 (x : Fin 20→Bool) (h : N x=D) : (x 5)=false ∧ (x 10)=true ∧ (x 14)=true := by
  have hr := congrArg (fun n : ℕ=>n%11) h
  unfold N at hr
  rw [Nat.add_mod,SparseResidueMenu.row_zero_filter w 11 x] at hr
  have hs : (Finset.univ.filter fun i : Fin 20=>w i%11≠0)={2,5,10,14,15} := by decide +kernel
  rw [hs] at hr
  have hw2 : w 2%11=9 := by decide +kernel
  have hw5 : w 5%11=7 := by decide +kernel
  have hw10 : w 10%11=10 := by decide +kernel
  have hw14 : w 14%11=4 := by decide +kernel
  have hw15 : w 15%11=2 := by decide +kernel
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton,hw2,hw5,hw10,hw14,hw15] at hr
  have hb : base%11=8 := by decide +kernel
  have hd : D%11=0 := by decide +kernel
  rw [hb,hd] at hr
  exact local11 (x 2) (x 5) (x 10) (x 14) (x 15) (by omega)
theorem local13 : ∀ x0 x4 x6 x10 x14 x16 : Bool, ((if x0 then 5 else 0)+(if x4 then 1 else 0)+(if x6 then 4 else 0)+(if x10 then 2 else 0)+(if x14 then 7 else 0)+(if x16 then 6 else 0))%13=7 → x10=true → x14=true → x16=true := by decide +kernel
theorem target13 (x : Fin 20→Bool) (h : N x=D) : (x 10)=true → (x 14)=true → (x 16)=true := by
  have hr := congrArg (fun n : ℕ=>n%13) h
  unfold N at hr
  rw [Nat.add_mod,SparseResidueMenu.row_zero_filter w 13 x] at hr
  have hs : (Finset.univ.filter fun i : Fin 20=>w i%13≠0)={0,4,6,10,14,16} := by decide +kernel
  rw [hs] at hr
  have hw0 : w 0%13=5 := by decide +kernel
  have hw4 : w 4%13=1 := by decide +kernel
  have hw6 : w 6%13=4 := by decide +kernel
  have hw10 : w 10%13=2 := by decide +kernel
  have hw14 : w 14%13=7 := by decide +kernel
  have hw16 : w 16%13=6 := by decide +kernel
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton,hw0,hw4,hw6,hw10,hw14,hw16] at hr
  have hb : base%13=6 := by decide +kernel
  have hd : D%13=0 := by decide +kernel
  rw [hb,hd] at hr
  exact local13 (x 0) (x 4) (x 6) (x 10) (x 14) (x 16) (by omega)
theorem no_target (x : Fin 20→Bool) : N x≠D := by
  intro h
  obtain ⟨h5,h10,h14⟩ := target11 x h
  have h16 := target13 x h h10 h14
  have h3 := target49 x h h14 h16
  exact target25 x h ⟨h3,h5,h10,h16⟩
#print axioms no_target
def termSum (x : Fin 20→Bool) : ℚ :=
  (fixed.map fun d=>(1:ℚ)/d).sum +
  ∑ i : Fin 20,if x i then (1:ℚ)/(start i:ℕ) else 1/(start i+1:ℕ)
theorem base_exact :
    (D:ℚ)*((fixed.map fun d=>(1:ℚ)/d).sum +
       ∑ i : Fin 20,(1:ℚ)/(start i+1:ℕ))=(base:ℚ) := by decide +kernel
theorem change_exact : ∀ i : Fin 20,
    (D:ℚ)*((1:ℚ)/(start i:ℕ)-1/(start i+1:ℕ))=(w i:ℚ) := by decide +kernel
theorem mass_transfer (x : Fin 20→Bool) : (D:ℚ)*termSum x=(N x:ℚ) := by
  unfold termSum N
  rw [Nat.cast_add,Nat.cast_sum]
  simp only [Nat.cast_ite,Nat.cast_zero]
  have ht (i : Fin 20) :
      (if x i then (1:ℚ)/(start i:ℕ) else 1/(start i+1:ℕ)) =
      (1:ℚ)/(start i+1:ℕ) +
      (if x i then (1:ℚ)/(start i:ℕ)-1/(start i+1:ℕ) else 0) := by
    split_ifs <;> ring
  have hs : (∑ i : Fin 20,if x i then (1:ℚ)/(start i:ℕ) else 1/(start i+1:ℕ)) =
      (∑ i : Fin 20,(1:ℚ)/(start i+1:ℕ))+
      ∑ i : Fin 20,if x i then (1:ℚ)/(start i:ℕ)-1/(start i+1:ℕ) else 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _=>ht i)
  rw [hs,←add_assoc,mul_add,base_exact,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  by_cases hx : x i=true
  · simpa only [hx,ite_true] using change_exact i
  · simp [hx]
theorem exact_exclusion (x : Fin 20→Bool) : termSum x≠1 := by
  intro h
  have he:=mass_transfer x
  rw [h,mul_one] at he
  exact no_target x (by exact_mod_cast he.symm)

#print axioms exact_exclusion
theorem mass_envelope : base<D ∧ D<base+(∑ i : Fin 20,w i) := by decide +kernel
#print axioms mass_envelope
end QuadJunction
