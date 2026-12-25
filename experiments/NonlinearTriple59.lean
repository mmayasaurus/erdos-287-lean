import Mathlib.Tactic
import SparseResidueMenu
import ParityCertificates
open scoped BigOperators
namespace NonlinearTriple59
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
def D : ℕ := 9014716836799586623329573573945377845159029877980505339167320652785333649613624539473353602148614605570705738411136004478202144000
def base : ℕ := 8989714576310071962829616839018281714354062620825560841371280406445900040362367428576970628839057984918464879852608757498074151502
def start : Fin 59→ℕ := ![67,70,73,79,82,85,93,96,99,106,109,112,115,118,121,124,127,134,137,144,149,152,155,158,161,168,171,174,177,180,185,188,195,198,201,204,215,222,229,232,235,238,241,244,247,250,253,256,259,262,269,272,275,278,283,286,289,292,301]
def fixed : List ℕ := [66,69,72,75,76,77,78,81,84,87,88,89,90,92,95,98,101,103,105,108,111,114,117,120,123,126,129,131,133,136,139,141,143,146,148,151,154,157,160,163,165,167,170,173,176,179,182,184,187,190,192,194,197,200,203,206,208,210,212,214,217,219,221,224,226,228,231,234,237,240,243,246,249,252,255,258,261,264,266,268,271,274,277,280,282,285,288,291,294,296,298,300,303]
def w (i : Fin 59) : ℕ := D/start i-D/(start i+1)
def N (x : Fin 59→Bool) : ℕ := base+∑ i,if x i then w i else 0
theorem relation25 : ∀ x8 x15 x20 x27 x45 x52 : Bool,((if x8 then 10 else 0)+(if x15 then 23 else 0)+(if x20 then 15 else 0)+(if x27 then 20 else 0)+(if x45 then 1 else 0)+(if x52 then 10 else 0))%25=23 → ¬ (x8=true ∧ x52=true) := by decide +kernel
def row25 (x : Fin 6→Bool) : ℕ := (∑ i,if x i then (![10,23,15,20,1,10] : Fin 6→ℕ) i else 0)%25
def idx25 : Fin 6→Fin 59 := ![8,15,20,27,45,52]
theorem target25 (x : Fin 59→Bool) (h : N x=D) : ¬ (x 8=true ∧ x 52=true) := by
  have hr := congrArg (fun n : ℕ=>n%25) h
  unfold N at hr
  rw [Nat.add_mod,SparseResidueMenu.row_zero_filter w 25 x] at hr
  have hs : (Finset.univ.filter fun i : Fin 59=>w i%25≠0)={8,15,20,27,45,52} := by decide +kernel
  rw [hs] at hr
  have hw8 : w 8%25=10 := by decide +kernel
  have hw15 : w 15%25=23 := by decide +kernel
  have hw20 : w 20%25=15 := by decide +kernel
  have hw27 : w 27%25=20 := by decide +kernel
  have hw45 : w 45%25=1 := by decide +kernel
  have hw52 : w 52%25=10 := by decide +kernel
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton,hw8,hw15,hw20,hw27,hw45,hw52] at hr
  have hb : base%25=2 := by decide +kernel
  have hd : D%25=0 := by decide +kernel
  rw [hb,hd] at hr
  exact relation25 (x 8) (x 15) (x 20) (x 27) (x 45) (x 52) (by omega)
theorem relation121 : ∀ x8 x10 x14 x33 x42 x46 x52 x55 : Bool,((if x8 then 88 else 0)+(if x10 then 66 else 0)+(if x14 then 28 else 0)+(if x33 then 44 else 0)+(if x42 then 107 else 0)+(if x46 then 66 else 0)+(if x52 then 22 else 0)+(if x55 then 77 else 0))%121=41 → (x46=true ∨ x52=true) ∧ (x52=true→x8=true) := by decide +kernel
def row121 (x : Fin 8→Bool) : ℕ := (∑ i,if x i then (![88,66,28,44,107,66,22,77] : Fin 8→ℕ) i else 0)%121
def idx121 : Fin 8→Fin 59 := ![8,10,14,33,42,46,52,55]
theorem target121 (x : Fin 59→Bool) (h : N x=D) : (x 46=true ∨ x 52=true) ∧ (x 52=true→x 8=true) := by
  have hr := congrArg (fun n : ℕ=>n%121) h
  unfold N at hr
  rw [Nat.add_mod,SparseResidueMenu.row_zero_filter w 121 x] at hr
  have hs : (Finset.univ.filter fun i : Fin 59=>w i%121≠0)={8,10,14,33,42,46,52,55} := by decide +kernel
  rw [hs] at hr
  have hw8 : w 8%121=88 := by decide +kernel
  have hw10 : w 10%121=66 := by decide +kernel
  have hw14 : w 14%121=28 := by decide +kernel
  have hw33 : w 33%121=44 := by decide +kernel
  have hw42 : w 42%121=107 := by decide +kernel
  have hw46 : w 46%121=66 := by decide +kernel
  have hw52 : w 52%121=22 := by decide +kernel
  have hw55 : w 55%121=77 := by decide +kernel
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton,hw8,hw10,hw14,hw33,hw42,hw46,hw52,hw55] at hr
  have hb : base%121=80 := by decide +kernel
  have hd : D%121=0 := by decide +kernel
  rw [hb,hd] at hr
  exact relation121 (x 8) (x 10) (x 14) (x 33) (x 42) (x 46) (x 52) (x 55) (by omega)
theorem relation23 : ∀ x12 x18 x24 x38 x46 x52 : Bool,((if x12 then 4 else 0)+(if x18 then 12 else 0)+(if x24 then 16 else 0)+(if x38 then 21 else 0)+(if x46 then 6 else 0)+(if x52 then 6 else 0))%23=21 → x46=x52 := by decide +kernel
def row23 (x : Fin 6→Bool) : ℕ := (∑ i,if x i then (![4,12,16,21,6,6] : Fin 6→ℕ) i else 0)%23
def idx23 : Fin 6→Fin 59 := ![12,18,24,38,46,52]
theorem target23 (x : Fin 59→Bool) (h : N x=D) : x 46=x 52 := by
  have hr := congrArg (fun n : ℕ=>n%23) h
  unfold N at hr
  rw [Nat.add_mod,SparseResidueMenu.row_zero_filter w 23 x] at hr
  have hs : (Finset.univ.filter fun i : Fin 59=>w i%23≠0)={12,18,24,38,46,52} := by decide +kernel
  rw [hs] at hr
  have hw12 : w 12%23=4 := by decide +kernel
  have hw18 : w 18%23=12 := by decide +kernel
  have hw24 : w 24%23=16 := by decide +kernel
  have hw38 : w 38%23=21 := by decide +kernel
  have hw46 : w 46%23=6 := by decide +kernel
  have hw52 : w 52%23=6 := by decide +kernel
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton,hw12,hw18,hw24,hw38,hw46,hw52] at hr
  have hb : base%23=2 := by decide +kernel
  have hd : D%23=0 := by decide +kernel
  rw [hb,hd] at hr
  exact relation23 (x 12) (x 18) (x 24) (x 38) (x 46) (x 52) (by omega)
theorem no_target (x : Fin 59→Bool) : N x≠D := by
  intro h
  have h25 := target25 x h
  have h121 := target121 x h
  have h23 := target23 x h
  have hz : x 52=true := by simpa only [h23,or_self] using h121.1
  exact h25 ⟨h121.2 hz,hz⟩
theorem pairwise25_121 :
    ∃ x : Fin 6→Bool,∃ y : Fin 8→Bool,row25 x=23 ∧ row121 y=41 ∧
      ∀ i j,idx25 i=idx121 j→x i=y j := by
  refine ⟨fun i=>(2:ℕ).testBit i.val,fun j=>(58:ℕ).testBit j.val,by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem pairwise25_23 :
    ∃ x : Fin 6→Bool,∃ y : Fin 6→Bool,row25 x=23 ∧ row23 y=21 ∧
      ∀ i j,idx25 i=idx23 j→x i=y j := by
  refine ⟨fun i=>(2:ℕ).testBit i.val,fun j=>(8:ℕ).testBit j.val,by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem pairwise121_23 :
    ∃ x : Fin 8→Bool,∃ y : Fin 6→Bool,row121 x=41 ∧ row23 y=21 ∧
      ∀ i j,idx121 i=idx23 j→x i=y j := by
  refine ⟨fun i=>(113:ℕ).testBit i.val,fun j=>(55:ℕ).testBit j.val,by decide +kernel,by decide +kernel,by decide +kernel⟩
def aff {n : ℕ} (c : Fin n→ZMod 2) (b : Fin n→Bool) : ZMod 2 := ∑ i,c i*(if b i then 1 else 0)
def aff25 : Fin 6→Bool := fun i=>(2:ℕ).testBit i.val
theorem aff25_witness : ∀ c : Fin 6→ZMod 2,∀ t : ZMod 2,(∀ x : Fin 6→Bool,row25 x=23→aff c x=t)→aff c aff25=t := by decide +kernel
def aff121 : Fin 8→Bool := fun i=>(24:ℕ).testBit i.val
theorem aff121_witness : ∀ c : Fin 8→ZMod 2,∀ t : ZMod 2,(∀ x : Fin 8→Bool,row121 x=41→aff c x=t)→aff c aff121=t := by decide +kernel
def aff23 : Fin 6→Bool := fun i=>(8:ℕ).testBit i.val
theorem aff23_witness : ∀ c : Fin 6→ZMod 2,∀ t : ZMod 2,(∀ x : Fin 6→Bool,row23 x=21→aff c x=t)→aff c aff23=t := by decide +kernel
theorem glue25_121 : ∀ i j,idx25 i=idx121 j→aff25 i=aff121 j := by decide +kernel
theorem glue25_23 : ∀ i j,idx25 i=idx23 j→aff25 i=aff23 j := by decide +kernel
theorem glue121_23 : ∀ i j,idx121 i=idx23 j→aff121 i=aff23 j := by decide +kernel
def termSum (x : Fin 59→Bool) : ℚ :=
  (fixed.map fun d=>(1:ℚ)/d).sum +
  ∑ i : Fin 59,if x i then (1:ℚ)/(start i:ℕ) else 1/(start i+1:ℕ)
theorem base_exact :
    (D:ℚ)*((fixed.map fun d=>(1:ℚ)/d).sum +
       ∑ i : Fin 59,(1:ℚ)/(start i+1:ℕ))=(base:ℚ) := by decide +kernel
theorem change_exact : ∀ i : Fin 59,
    (D:ℚ)*((1:ℚ)/(start i:ℕ)-1/(start i+1:ℕ))=(w i:ℚ) := by decide +kernel
theorem mass_transfer (x : Fin 59→Bool) : (D:ℚ)*termSum x=(N x:ℚ) := by
  unfold termSum N
  rw [Nat.cast_add,Nat.cast_sum]
  simp only [Nat.cast_ite,Nat.cast_zero]
  have ht (i : Fin 59) :
      (if x i then (1:ℚ)/(start i:ℕ) else 1/(start i+1:ℕ)) =
      (1:ℚ)/(start i+1:ℕ) +
      (if x i then (1:ℚ)/(start i:ℕ)-1/(start i+1:ℕ) else 0) := by
    split_ifs <;> ring
  have hs : (∑ i : Fin 59,if x i then (1:ℚ)/(start i:ℕ) else 1/(start i+1:ℕ)) =
      (∑ i : Fin 59,(1:ℚ)/(start i+1:ℕ))+
      ∑ i : Fin 59,if x i then (1:ℚ)/(start i:ℕ)-1/(start i+1:ℕ) else 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _=>ht i)
  rw [hs,←add_assoc,mul_add,base_exact,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  by_cases hx : x i=true
  · simpa only [hx,ite_true] using change_exact i
  · simp [hx]
theorem exact_exclusion (x : Fin 59→Bool) : termSum x≠1 := by
  intro h
  have he:=mass_transfer x
  rw [h,mul_one] at he
  exact no_target x (by exact_mod_cast he.symm)
#print axioms exact_exclusion
#print axioms aff25_witness
#print axioms aff121_witness
#print axioms aff23_witness
#print axioms pairwise25_121
#print axioms pairwise25_23
#print axioms pairwise121_23
end NonlinearTriple59
