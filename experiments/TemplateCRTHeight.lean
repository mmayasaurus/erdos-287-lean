module
public import TemplateCRTList
@[expose] public section
namespace Erdos287

theorem crtList_lcm_le_prod (A : List (Nat × Nat)) (hpos : ∀ e∈A,0<e.2) :
    crtListLcm A≤crtListModulus A := by
  induction A with
  | nil => decide
  | cons e A ih =>
    change Nat.lcm e.2 (crtListLcm A)≤e.2*crtListModulus A
    have h1 : Nat.lcm e.2 (crtListLcm A)∣e.2*crtListLcm A :=
      Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _)
    have ha := hpos e (by simp)
    have hb := crtList_lcm_pos A (fun d hd=>hpos d (by simp [hd]))
    exact (Nat.le_of_dvd (Nat.mul_pos ha hb) h1).trans
      (Nat.mul_le_mul_left _ (ih (fun d hd=>hpos d (by simp [hd]))))

theorem crtList_prod_le_pow (A : List (Nat × Nat)) (B : Nat)
    (h : ∀ e∈A,e.2≤B) :
    crtListModulus A≤B^A.length := by
  induction A with
  | nil => simp [crtListModulus]
  | cons e A ih =>
    change e.2*crtListModulus A≤B^(A.length+1)
    rw [Nat.pow_succ,Nat.mul_comm (B^A.length) B]
    exact Nat.mul_le_mul (h e (by simp)) (ih (fun d hd=>h d (by simp [hd])))

theorem labels_product_common (C : List Nat) :
    ∀ a∈C,a∣C.prod := fun a ha=>List.dvd_prod ha

theorem labels_product_height (C : List Nat) (B : Nat) (h : ∀ a∈C,a≤B) :
    C.prod≤B^C.length := by
  induction C with
  | nil => simp
  | cons a C ih =>
    rw [List.prod_cons,List.length_cons,Nat.pow_succ,Nat.mul_comm (B^C.length) B]
    exact Nat.mul_le_mul (h a (by simp)) (ih (fun d hd=>h d (by simp [hd])))

#print axioms crtList_lcm_le_prod
#print axioms crtList_prod_le_pow
#print axioms labels_product_common
#print axioms labels_product_height
end Erdos287
