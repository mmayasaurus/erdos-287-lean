module
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Nat.Prime.Basic
@[expose] public section
namespace Erdos287

/-- For two denominators, the common factor is bounded by their span,
so their lcm is at least their product divided by that span. -/
theorem two_lcm_height (a b D : ℕ) (_ha : 0<a) (hab : a<b)
    (hspan : b-a≤D) :
    a*b ≤ D*(a.lcm b) := by
  have hg : Nat.gcd a b≤D := by
    have hdiv : Nat.gcd a b ∣ b-a :=
      Nat.dvd_sub (Nat.gcd_dvd_right a b) (Nat.gcd_dvd_left a b)
    exact (Nat.le_of_dvd (by omega) hdiv).trans hspan
  rw [← Nat.gcd_mul_lcm]
  exact Nat.mul_le_mul_right _ hg

/-- Multiplication of a new denominator into the lcm loses only
its gcd with the already aggregated lcm. -/
theorem lcm_height_step (L a G : ℕ) (hG : Nat.gcd L a≤G) :
    L*a ≤ G*(L.lcm a) := by
  rw [← Nat.gcd_mul_lcm]
  exact Nat.mul_le_mul_right _ hG

/-- A new denominator's gcd with the lcm of old denominators
divides its product of pairwise gcds. -/
theorem gcd_lcm_list_bound (a : ℕ) (L : List ℕ) :
    Nat.gcd a (L.foldr Nat.lcm 1) ∣ (L.map (Nat.gcd a)).prod := by
  induction L with
  | nil => simp
  | cons b L ih =>
    simp only [List.foldr_cons,List.map_cons,List.prod_cons]
    have hdiv : Nat.lcm b (L.foldr Nat.lcm 1) ∣ b*(L.foldr Nat.lcm 1) := by
      exact ⟨Nat.gcd b (L.foldr Nat.lcm 1), by rw [Nat.mul_comm (Nat.lcm b (L.foldr Nat.lcm 1)), Nat.gcd_mul_lcm]⟩
    have hmono : Nat.gcd a (Nat.lcm b (L.foldr Nat.lcm 1)) ∣
        Nat.gcd a (b*(L.foldr Nat.lcm 1)) :=
      Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (Nat.dvd_trans (Nat.gcd_dvd_right _ _) hdiv)
    exact Nat.dvd_trans hmono (Nat.dvd_trans (Nat.gcd_mul_right_dvd_mul_gcd _ _ _) (Nat.mul_dvd_mul (dvd_refl _) ih))

/-- The pairwise gcd loss of a whole list, grouping by its first element. -/
def pairwiseGcdProduct : List ℕ → ℕ
  | [] => 1
  | a::L => (L.map (Nat.gcd a)).prod * pairwiseGcdProduct L

theorem list_lcm_height (L : List ℕ) (hpos : ∀ a∈L, 0<a) :
    L.prod ≤ pairwiseGcdProduct L * L.foldr Nat.lcm 1 := by
  have hgPos (a : ℕ) (ha : 0<a) (K : List ℕ) : 0 < (K.map (Nat.gcd a)).prod := by
    induction K with
    | nil => simp
    | cons b K ih =>
      simp only [List.map_cons,List.prod_cons]
      exact Nat.mul_pos (Nat.gcd_pos_of_pos_left b ha) ih
  induction L with
  | nil => simp [pairwiseGcdProduct]
  | cons a L ih =>
    have ha := hpos a (by simp)
    have hpL : ∀ b∈L, 0<b := fun b hb => hpos b (by simp [hb])
    have hgpos := hgPos a ha L
    have hG := Nat.le_of_dvd hgpos (gcd_lcm_list_bound a L)
    have hnew := lcm_height_step a (L.foldr Nat.lcm 1) _ hG
    simp only [List.prod_cons,List.foldr_cons,pairwiseGcdProduct]
    calc
      a*L.prod ≤ a*(pairwiseGcdProduct L * L.foldr Nat.lcm 1) := Nat.mul_le_mul_left _ (ih hpL)
      _ = pairwiseGcdProduct L * (a * L.foldr Nat.lcm 1) := by ac_rfl
      _ ≤ pairwiseGcdProduct L * ((L.map (Nat.gcd a)).prod * Nat.lcm a (L.foldr Nat.lcm 1)) :=
        Nat.mul_le_mul_left _ hnew
      _ = _ := by ac_rfl

theorem map_gcd_product_le (a D : ℕ) (L : List ℕ)
    (h : ∀ b∈L, Nat.gcd a b≤D) :
    (L.map (Nat.gcd a)).prod ≤ D^L.length := by
  induction L with
  | nil => simp
  | cons b L ih =>
    simp only [List.map_cons,List.prod_cons,List.length_cons,Nat.pow_succ]
    rw [Nat.mul_comm (D^L.length)]
    exact Nat.mul_le_mul (h b (by simp)) (ih (fun x hx => h x (by simp [hx])))

def pairCount : ℕ → ℕ
  | 0 => 0
  | n+1 => n+pairCount n

theorem pairwise_gcd_span_bound (L : List ℕ) (D : ℕ)
    (h : L.Pairwise (fun a b => Nat.gcd a b≤D)) :
    pairwiseGcdProduct L ≤ D^(pairCount L.length) := by
  induction L with
  | nil => simp [pairwiseGcdProduct,pairCount]
  | cons a L ih =>
    simp only [pairwiseGcdProduct,List.length_cons,pairCount,Nat.pow_add]
    exact Nat.mul_le_mul (map_gcd_product_le a D L (List.pairwise_cons.mp h).1)
      (ih (List.pairwise_cons.mp h).2)

theorem bounded_gcd_lcm_height (L : List ℕ) (D : ℕ)
    (hp : ∀ a∈L, 0<a)
    (h : L.Pairwise (fun a b => Nat.gcd a b≤D)) :
    L.prod ≤ D^(pairCount L.length)*L.foldr Nat.lcm 1 :=
  (list_lcm_height L hp).trans (Nat.mul_le_mul_right _ (pairwise_gcd_span_bound L D h))

#print axioms bounded_gcd_lcm_height
#print axioms list_lcm_height
#print axioms gcd_lcm_list_bound
#print axioms two_lcm_height
#print axioms lcm_height_step
end Erdos287
