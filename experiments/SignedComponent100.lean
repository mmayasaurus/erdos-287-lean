import SparseResidueMenu
import SignedImbalanceDecoder
open scoped BigOperators
namespace SignedComponent100
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def D : ℕ := 81739038187720308107777018388033600
def base : ℕ := 81577628309504204475556169964974871
def start : Fin 7 → ℕ := ![76, 38, 32, 87, 94, 25, 51]
def fixed : List ℕ := [23, 24, 27, 29, 31, 34, 35, 37, 40, 42, 43, 45, 46, 47, 48, 50, 53, 54, 56, 58, 60, 62, 64, 66, 67, 69, 71, 73, 75, 78, 80, 82, 83, 84, 85, 86, 89, 90, 91, 92, 93, 96, 97, 98, 99, 100]
def w : Fin 7 → ℕ := ![13967709874866764885129360626800, 55154546685371328007946706064800, 77404392223219988738425206806850, 10676467892857929481162097490600, 9153307747785028903446474623520, 125752366442646627858118489827744, 30821658441825153886793747506800]
def N (x : Fin 7→Bool) : ℕ := base+∑ i,if x i then w i else 0
theorem row11 (x : Fin 7→Bool) (h : N x=D) :
    ((if x 0 then 9 else 0)+(if x 2 then 10 else 0)+(if x 3 then 1 else 0))%11=10 := by
  have hr := congrArg (fun n : ℕ=>n%11) h
  unfold N at hr
  rw [Nat.add_mod,SparseResidueMenu.row_zero_filter w 11 x] at hr
  have hs : (Finset.univ.filter fun i : Fin 7=>w i%11≠0)={0,2,3} := by decide +kernel
  rw [hs] at hr
  have hw0 : w 0%11=9 := by decide +kernel
  have hw2 : w 2%11=10 := by decide +kernel
  have hw3 : w 3%11=1 := by decide +kernel
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton,hw0,hw2,hw3] at hr
  have hb : base%11=1 := by decide +kernel
  have hd : D%11=0 := by decide +kernel
  rw [hb,hd] at hr
  omega
theorem row19 (x : Fin 7→Bool) (h : N x=D) :
    ((if x 0 then 15 else 0)+(if x 1 then 11 else 0)+(if x 4 then 7 else 0))%19=7 := by
  have hr := congrArg (fun n : ℕ=>n%19) h
  unfold N at hr
  rw [Nat.add_mod,SparseResidueMenu.row_zero_filter w 19 x] at hr
  have hs : (Finset.univ.filter fun i : Fin 7=>w i%19≠0)={0,1,4} := by decide +kernel
  rw [hs] at hr
  have hw0 : w 0%19=15 := by decide +kernel
  have hw1 : w 1%19=11 := by decide +kernel
  have hw4 : w 4%19=7 := by decide +kernel
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton,hw0,hw1,hw4] at hr
  have hb : base%19=12 := by decide +kernel
  have hd : D%19=0 := by decide +kernel
  rw [hb,hd] at hr
  omega
theorem row13 (x : Fin 7→Bool) (h : N x=D) :
    ((if x 1 then 9 else 0)+(if x 5 then 7 else 0)+(if x 6 then 10 else 0))%13=0 := by
  have hr := congrArg (fun n : ℕ=>n%13) h
  unfold N at hr
  rw [Nat.add_mod,SparseResidueMenu.row_zero_filter w 13 x] at hr
  have hs : (Finset.univ.filter fun i : Fin 7=>w i%13≠0)={1,5,6} := by decide +kernel
  rw [hs] at hr
  have hw1 : w 1%13=9 := by decide +kernel
  have hw5 : w 5%13=7 := by decide +kernel
  have hw6 : w 6%13=10 := by decide +kernel
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton,hw1,hw5,hw6] at hr
  have hb : base%13=0 := by decide +kernel
  have hd : D%13=0 := by decide +kernel
  rw [hb,hd] at hr
  omega
def v : Fin 7→Bool := ![false, false, true, false, true, false, false]
theorem local_component : ∀ x0 x1 x2 x3 x4 x5 x6 : Bool,
    ((if x0 then 9 else 0)+(if x2 then 10 else 0)+(if x3 then 1 else 0))%11=10 → ((if x0 then 15 else 0)+(if x1 then 11 else 0)+(if x4 then 7 else 0))%19=7 → ((if x1 then 9 else 0)+(if x5 then 7 else 0)+(if x6 then 10 else 0))%13=0 →
    (x0=false ∧ x1=false ∧ x2=true ∧ x3=false ∧ x4=true ∧ x5=false ∧ x6=false) ∨
    (x0=true ∧ x1=true ∧ x2=false ∧ x3=true ∧ x4=false ∧ x5=true ∧ x6=true) := by intro x0 x1 x2 x3 x4 x5 x6; cases x0 <;> cases x1 <;> cases x2 <;> cases x3 <;> cases x4 <;> cases x5 <;> cases x6 <;> decide +kernel
theorem two_masks (x : Fin 7→Bool) (h : N x=D) : x=v ∨ x=fun i=> !v i := by
  have hx := local_component (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (row11 x h) (row19 x h) (row13 x h)
  rcases hx with hx|hx
  · left; funext i; fin_cases i <;> simp [v] <;> tauto
  · right; funext i; fin_cases i <;> simp [v] <;> tauto
theorem exact_decoder_rejects :
    (2*((D:ℤ)-(base:ℤ))-∑ i : Fin 7,(w i:ℤ))^2≠
    (2*(∑ i : Fin 7,if v i then (w i:ℤ) else 0)-∑ i : Fin 7,(w i:ℤ))^2 := by decide +kernel
theorem two_mass_straddle : N v<D ∧ D<N (fun i=> !v i) := by decide +kernel
theorem no_target (x : Fin 7→Bool) : N x≠D := by
  intro h
  have hm := (signed_mask_compression v x 0).mp (two_masks x h)
  have he : (D:ℤ)=(base:ℤ)+∑ i : Fin 7,if x i then (w i:ℤ) else 0 := by
    have hh : (N x:ℤ)=(D:ℤ) := by exact_mod_cast h
    push_cast [N] at hh
    exact hh.symm
  exact exact_decoder_rejects ((signed_component_target_square (fun i : Fin 7=>(w i:ℤ)) v 0 base D).mp ⟨x,hm,he⟩)
#print axioms no_target
def termSum (x : Fin 7→Bool) : ℚ :=
  (fixed.map fun d=>(1:ℚ)/d).sum +
  ∑ i : Fin 7,if x i then (1:ℚ)/(start i:ℕ) else 1/(start i+1:ℕ)
theorem base_exact :
    (D:ℚ)*((fixed.map fun d=>(1:ℚ)/d).sum +
       ∑ i : Fin 7,(1:ℚ)/(start i+1:ℕ))=(base:ℚ) := by decide +kernel
theorem change_exact : ∀ i : Fin 7,
    (D:ℚ)*((1:ℚ)/(start i:ℕ)-1/(start i+1:ℕ))=(w i:ℚ) := by decide +kernel
theorem mass_transfer (x : Fin 7→Bool) : (D:ℚ)*termSum x=(N x:ℚ) := by
  unfold termSum N
  rw [Nat.cast_add,Nat.cast_sum]
  simp only [Nat.cast_ite,Nat.cast_zero]
  have ht (i : Fin 7) :
      (if x i then (1:ℚ)/(start i:ℕ) else 1/(start i+1:ℕ)) =
      (1:ℚ)/(start i+1:ℕ) +
      (if x i then (1:ℚ)/(start i:ℕ)-1/(start i+1:ℕ) else 0) := by
    split_ifs <;> ring
  have hs : (∑ i : Fin 7,if x i then (1:ℚ)/(start i:ℕ) else 1/(start i+1:ℕ)) =
      (∑ i : Fin 7,(1:ℚ)/(start i+1:ℕ))+
      ∑ i : Fin 7,if x i then (1:ℚ)/(start i:ℕ)-1/(start i+1:ℕ) else 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _=>ht i)
  rw [hs,←add_assoc,mul_add,base_exact,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  by_cases hx : x i=true
  · simpa only [hx,ite_true] using change_exact i
  · simp [hx]
theorem exact_exclusion (x : Fin 7→Bool) : termSum x≠1 := by
  intro h
  have he:=mass_transfer x
  rw [h,mul_one] at he
  exact no_target x (by exact_mod_cast he.symm)

#print axioms exact_exclusion
theorem mass_envelope : base<D ∧ D<base+(∑ i : Fin 7,w i) := by decide +kernel
#print axioms mass_envelope
def bit (m i : ℕ) : ℕ := m/2^i%2
def rowOK11 (m : ℕ) : Bool := decide ((9*bit m 0+10*bit m 2+bit m 3)%11=10)
def rowOK19 (m : ℕ) : Bool := decide ((15*bit m 0+11*bit m 1+7*bit m 4)%19=7)
def rowOK13 (m : ℕ) : Bool := decide ((9*bit m 1+7*bit m 5+10*bit m 6)%13=0)
theorem actual_two_masks : (List.range 128).filter (fun m=>rowOK11 m && rowOK19 m && rowOK13 m)=[20,107] := by decide +kernel
#print axioms actual_two_masks
end SignedComponent100

