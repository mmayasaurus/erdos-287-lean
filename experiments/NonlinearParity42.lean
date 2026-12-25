import Mathlib.Tactic
import SparseResidueMenu
import ParityCertificates
open scoped BigOperators
namespace NonlinearParity42
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
def D : ℕ := 337293588832926264639465766794841407432394382785157234228847021917234018060677390066992000
def base : ℕ := 336625056128233915424834513090319998316861897035799076490939445506826935491915106166726371
def start : Fin 42→ℕ := ![46,49,52,59,62,65,68,71,74,77,80,83,86,93,96,99,102,105,108,111,117,120,123,126,131,134,141,148,151,154,159,166,177,180,183,190,193,196,199,202,205,208]
def fixed : List ℕ := [45,48,51,54,56,58,61,64,67,70,73,76,79,82,85,88,90,92,95,98,101,104,107,110,113,114,115,116,119,122,125,128,130,133,136,138,140,143,145,147,150,153,156,158,161,163,165,168,170,172,174,176,179,182,185,187,189,192,195,198,201,204,207,210]
def w (i : Fin 42) : ℕ := D/start i-D/(start i+1)
def N (x : Fin 42→Bool) : ℕ := base+∑ i,if x i then w i else 0
theorem relation121 : ∀ x5 x9 x15 x21 x24 x29 x41 : Bool,((if x5 then 44 else 0)+(if x9 then 66 else 0)+(if x15 then 11 else 0)+(if x21 then 112 else 0)+(if x24 then 22 else 0)+(if x29 then 33 else 0)+(if x41 then 33 else 0))%121=112 → x41=true → x5≠x9 := by decide +kernel
def row121 (x : Fin 7→Bool) : ℕ := (∑ i,if x i then (![44,66,11,112,22,33,33] : Fin 7→ℕ) i else 0)%121
def idx121 : Fin 7→Fin 42 := ![5,9,15,21,24,29,41]
theorem target121 (x : Fin 42→Bool) (h : N x=D) : x 41=true → x 5≠x 9 := by
  have hr := congrArg (fun n : ℕ=>n%121) h
  unfold N at hr
  rw [Nat.add_mod,SparseResidueMenu.row_zero_filter w 121 x] at hr
  have hs : (Finset.univ.filter fun i : Fin 42=>w i%121≠0)={5,9,15,21,24,29,41} := by decide +kernel
  rw [hs] at hr
  have hw5 : w 5%121=44 := by decide +kernel
  have hw9 : w 9%121=66 := by decide +kernel
  have hw15 : w 15%121=11 := by decide +kernel
  have hw21 : w 21%121=112 := by decide +kernel
  have hw24 : w 24%121=22 := by decide +kernel
  have hw29 : w 29%121=33 := by decide +kernel
  have hw41 : w 41%121=33 := by decide +kernel
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton,hw5,hw9,hw15,hw21,hw24,hw29,hw41] at hr
  have hb : base%121=9 := by decide +kernel
  have hd : D%121=0 := by decide +kernel
  rw [hb,hd] at hr
  exact relation121 (x 5) (x 9) (x 15) (x 21) (x 24) (x 29) (x 41) (by omega)
theorem relation169 : ∀ x2 x5 x9 x20 x41 : Bool,((if x2 then 39 else 0)+(if x5 then 65 else 0)+(if x9 then 143 else 0)+(if x20 then 130 else 0)+(if x41 then 52 else 0))%169=91 → x41=true ∧ x5=x9 := by decide +kernel
def row169 (x : Fin 5→Bool) : ℕ := (∑ i,if x i then (![39,65,143,130,52] : Fin 5→ℕ) i else 0)%169
def idx169 : Fin 5→Fin 42 := ![2,5,9,20,41]
theorem target169 (x : Fin 42→Bool) (h : N x=D) : x 41=true ∧ x 5=x 9 := by
  have hr := congrArg (fun n : ℕ=>n%169) h
  unfold N at hr
  rw [Nat.add_mod,SparseResidueMenu.row_zero_filter w 169 x] at hr
  have hs : (Finset.univ.filter fun i : Fin 42=>w i%169≠0)={2,5,9,20,41} := by decide +kernel
  rw [hs] at hr
  have hw2 : w 2%169=39 := by decide +kernel
  have hw5 : w 5%169=65 := by decide +kernel
  have hw9 : w 9%169=143 := by decide +kernel
  have hw20 : w 20%169=130 := by decide +kernel
  have hw41 : w 41%169=52 := by decide +kernel
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton,hw2,hw5,hw9,hw20,hw41] at hr
  have hb : base%169=78 := by decide +kernel
  have hd : D%169=0 := by decide +kernel
  rw [hb,hd] at hr
  exact relation169 (x 2) (x 5) (x 9) (x 20) (x 41) (by omega)
theorem no_target (x : Fin 42→Bool) : N x≠D := by
  intro h
  have h2:=target169 x h
  exact target121 x h h2.1 h2.2

/-- A common assignment satisfying every affine consequence of each row,
even though the actual menus are incompatible. -/
def aff {n : ℕ} (c : Fin n→ZMod 2) (b : Fin n→Bool) : ZMod 2 :=
    ∑ i,c i*(if b i then 1 else 0)
def x121 : Fin 7→Bool := ![false,false,false,true,true,false,true]
def x169 : Fin 5→Bool := ![true,false,false,false,true]
theorem aff121_witness : ∀ c : Fin 7→ZMod 2,∀ t : ZMod 2,
    (∀ x : Fin 7→Bool,row121 x=112→aff c x=t)→aff c x121=t := by decide +kernel
theorem aff169_witness : ∀ c : Fin 5→ZMod 2,∀ t : ZMod 2,
    (∀ x : Fin 5→Bool,row169 x=91→aff c x=t)→aff c x169=t := by decide +kernel
theorem affine_glue : ∀ i j,idx121 i=idx169 j→x121 i=x169 j := by decide +kernel
def termSum (x : Fin 42→Bool) : ℚ :=
  (fixed.map fun d=>(1:ℚ)/d).sum +
  ∑ i : Fin 42,if x i then (1:ℚ)/(start i:ℕ) else 1/(start i+1:ℕ)
theorem base_exact :
    (D:ℚ)*((fixed.map fun d=>(1:ℚ)/d).sum +
       ∑ i : Fin 42,(1:ℚ)/(start i+1:ℕ))=(base:ℚ) := by decide +kernel
theorem change_exact : ∀ i : Fin 42,
    (D:ℚ)*((1:ℚ)/(start i:ℕ)-1/(start i+1:ℕ))=(w i:ℚ) := by decide +kernel
theorem mass_transfer (x : Fin 42→Bool) : (D:ℚ)*termSum x=(N x:ℚ) := by
  unfold termSum N
  rw [Nat.cast_add,Nat.cast_sum]
  simp only [Nat.cast_ite,Nat.cast_zero]
  have ht (i : Fin 42) :
      (if x i then (1:ℚ)/(start i:ℕ) else 1/(start i+1:ℕ)) =
      (1:ℚ)/(start i+1:ℕ) +
      (if x i then (1:ℚ)/(start i:ℕ)-1/(start i+1:ℕ) else 0) := by
    split_ifs <;> ring
  have hs : (∑ i : Fin 42,if x i then (1:ℚ)/(start i:ℕ) else 1/(start i+1:ℕ)) =
      (∑ i : Fin 42,(1:ℚ)/(start i+1:ℕ))+
      ∑ i : Fin 42,if x i then (1:ℚ)/(start i:ℕ)-1/(start i+1:ℕ) else 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _=>ht i)
  rw [hs,←add_assoc,mul_add,base_exact,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  by_cases hx : x i=true
  · simpa only [hx,ite_true] using change_exact i
  · simp [hx]
theorem exact_exclusion (x : Fin 42→Bool) : termSum x≠1 := by
  intro h
  have he:=mass_transfer x
  rw [h,mul_one] at he
  exact no_target x (by exact_mod_cast he.symm)
#print axioms exact_exclusion
#print axioms aff121_witness
#print axioms aff169_witness
#print axioms affine_glue
end NonlinearParity42
