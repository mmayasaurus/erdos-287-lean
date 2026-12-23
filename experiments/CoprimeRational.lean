module
public import CutRecurrence
public import Mathlib.Data.Rat.Lemmas
@[expose] public section
namespace Erdos287

theorem add_coprime_den_product (u v : Rat) (hc : u.den.Coprime v.den) :
    (u+v).den = u.den*v.den := by
  let A := u.den
  let B := v.den
  let N := (u.num*(B:Int)+v.num*(A:Int)).natAbs
  have hA : A≠0 := u.den_nz
  have hB : B≠0 := v.den_nz
  have huc : u.num.natAbs.Coprime A := by exact u.reduced
  have hvc : v.num.natAbs.Coprime B := by exact v.reduced
  have hNA : N.Coprime A := by
    have h1 : (u.num*(B:Int)).natAbs.Coprime A := by
      rw [Int.natAbs_mul,Int.natAbs_natCast]
      exact huc.mul_left hc.symm
    change N.gcd A=1
    dsimp [N]
    change Int.gcd (u.num*(B:Int)+v.num*(A:Int)) (A:Int)=1
    rw [Int.gcd_add_mul_right_left]
    rw [Int.gcd_eq_natAbs_gcd_natAbs,Int.natAbs_natCast]
    exact h1
  have hNB : N.Coprime B := by
    have h1 : (v.num*(A:Int)).natAbs.Coprime B := by
      rw [Int.natAbs_mul,Int.natAbs_natCast]
      exact hvc.mul_left hc
    change N.gcd B=1
    dsimp [N]
    rw [Int.add_comm]
    change Int.gcd (v.num*(A:Int)+u.num*(B:Int)) (B:Int)=1
    rw [Int.gcd_add_mul_right_left]
    rw [Int.gcd_eq_natAbs_gcd_natAbs,Int.natAbs_natCast]
    exact h1
  have hNC := hNA.mul_right hNB
  rw [Rat.den_add]
  change A*B/(N.gcd (A*B)) = A*B
  rw [show N.gcd (A*B)=1 from hNC,Nat.div_one]

theorem sum_coprime_den_product (rs : List Rat)
    (hc : rs.Pairwise (fun u v => u.den.Coprime v.den)) :
    rs.sum.den = (rs.map Rat.den).prod := by
  induction rs with
  | nil => decide
  | cons r rs ih =>
    obtain ⟨hhead,htail⟩ := List.pairwise_cons.mp hc
    have hprod : r.den.Coprime (rs.map Rat.den).prod := by
      clear htail ih hc
      induction rs with
      | nil => simp
      | cons a rs ih =>
        simp only [List.map_cons,List.prod_cons]
        exact (hhead a (by simp)).mul_right (ih (fun b hb => hhead b (by simp [hb])))
    have hcop : r.den.Coprime rs.sum.den := by rw [ih htail];exact hprod
    simp only [List.sum_cons,List.map_cons,List.prod_cons,add_coprime_den_product _ _ hcop,ih htail]

theorem unitSum_flatten_blocks (bs : List (List Nat)) :
    unitSum bs.flatten = (bs.map unitSum).sum := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.flatten_cons,List.map_cons,List.sum_cons,unitSum_append,ih]

theorem components_coprime_reduced (bs : List (List Nat))
    (hc : bs.Pairwise (fun b c => (listLCM b).Coprime (listLCM c)))
    (hp : ∀ b ∈ bs, ∀ d ∈ b, 0<d) :
    (bs.map unitSum).Pairwise (fun u v => u.den.Coprime v.den) := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    obtain ⟨hhead,htail⟩ := List.pairwise_cons.mp hc
    apply List.pairwise_cons.mpr
    constructor
    · intro r hr
      obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hr
      have hb := reduced_den_divides_common_multiple b _ (listLCM_pos b (hp b (by simp)))
        (hp b (by simp)) (fun d hd => dvd_listLCM _ _ hd)
      have hcd := reduced_den_divides_common_multiple c _ (listLCM_pos c (hp c (by simp [hc])))
        (hp c (by simp [hc])) (fun d hd => dvd_listLCM _ _ hd)
      exact (hhead c hc).coprime_dvd_left hb |>.coprime_dvd_right hcd
    · exact ih htail (fun c hc => hp c (by simp [hc]))

/-- Exact separator rule for a decomposition into components having
    pairwise coprime LCMs. This does not require consecutive components. -/
theorem separator_product_identity (T : List Nat) (bs : List (List Nat))
    (hc : bs.Pairwise (fun b c => (listLCM b).Coprime (listLCM c)))
    (hp : ∀ b ∈ bs, ∀ d ∈ b, 0<d)
    (hs : unitSum (T++bs.flatten)=1) :
    ((bs.map unitSum).map Rat.den).prod = (unitSum T).den := by
  have h := sum_coprime_den_product (bs.map unitSum) (components_coprime_reduced bs hc hp)
  rw [← unitSum_flatten_blocks] at h
  rw [← split_reduced_den_equal T bs.flatten hs] at h
  exact h.symm

theorem separator_lcm_budget (T : List Nat) (bs : List (List Nat))
    (ht : ∀ d ∈ T, 0<d)
    (hc : bs.Pairwise (fun b c => (listLCM b).Coprime (listLCM c)))
    (hp : ∀ b ∈ bs, ∀ d ∈ b, 0<d)
    (hs : unitSum (T++bs.flatten)=1) :
    ((bs.map unitSum).map Rat.den).prod ∣ listLCM T := by
  rw [separator_product_identity T bs hc hp hs]
  exact reduced_den_divides_common_multiple T _ (listLCM_pos T ht) ht
    (fun d hd => dvd_listLCM _ _ hd)

theorem single_separator_identity (d : Nat) (bs : List (List Nat))
    (hd : 0<d)
    (hc : bs.Pairwise (fun b c => (listLCM b).Coprime (listLCM c)))
    (hp : ∀ b ∈ bs, ∀ x ∈ b, 0<x)
    (hs : unitSum ([d]++bs.flatten)=1) :
    ((bs.map unitSum).map Rat.den).prod = d := by
  rw [separator_product_identity [d] bs hc hp hs]
  simp [unitSum,Rat.inv_def]
  rw [← Rat.normalize_eq_mkRat hd.ne',Rat.normalize_eq]
  simp

theorem separator_component_budget (T : List Nat) (bs : List (List Nat))
    (ht : ∀ d ∈ T, 0<d)
    (hc : bs.Pairwise (fun b c => (listLCM b).Coprime (listLCM c)))
    (hp : ∀ b ∈ bs, ∀ d ∈ b, 0<d)
    (hs : unitSum (T++bs.flatten)=1) (b : List Nat) (hb : b ∈ bs) :
    (unitSum b).den ∣ (listLCM T).gcd (listLCM b) := by
  have h := separator_lcm_budget T bs ht hc hp hs
  have hmem : (unitSum b).den ∈ ((bs.map unitSum).map Rat.den) :=
    List.mem_map.mpr ⟨unitSum b,List.mem_map.mpr ⟨b,hb,rfl⟩,rfl⟩
  have hdiv : ∀ xs : List Nat, ∀ d ∈ xs, d ∣ xs.prod := by
    intro xs
    induction xs with
    | nil => simp
    | cons a xs ih =>
      intro d hd
      rcases List.mem_cons.mp hd with rfl | hd
      · exact Nat.dvd_mul_right _ _
      · exact Nat.dvd_trans (ih d hd) (Nat.dvd_mul_left _ _)
  apply Nat.dvd_gcd
  · exact Nat.dvd_trans (hdiv _ _ hmem) h
  · exact reduced_den_divides_common_multiple b _ (listLCM_pos b (hp b hb)) (hp b hb)
      (fun d hd => dvd_listLCM _ _ hd)

theorem separator_component_mass (T : List Nat) (bs : List (List Nat))
    (ht : ∀ d ∈ T, 0<d)
    (hc : bs.Pairwise (fun b c => (listLCM b).Coprime (listLCM c)))
    (hp : ∀ b ∈ bs, ∀ d ∈ b, 0<d)
    (hs : unitSum (T++bs.flatten)=1) (b : List Nat) (hb : b ∈ bs) (hne : b≠[]) :
    1 ≤ ((listLCM T).gcd (listLCM b):Rat)*unitSum b := by
  exact positive_rational_grid_mass _ _ (unitSum_positive b hne (hp b hb))
    (separator_component_budget T bs ht hc hp hs b hb)
    (Nat.gcd_pos_of_pos_right _ (listLCM_pos b (hp b hb)))

#print axioms separator_component_mass
#print axioms separator_component_budget
#print axioms separator_product_identity
#print axioms separator_lcm_budget
#print axioms single_separator_identity
#print axioms sum_coprime_den_product
#print axioms unitSum_flatten_blocks
#print axioms add_coprime_den_product
end Erdos287
