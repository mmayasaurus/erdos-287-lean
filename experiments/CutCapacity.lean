module
public import EndpointPrimeRecurrence
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
@[expose] public section
namespace Erdos287

theorem unitSum_nonneg (xs : List Nat) : 0 ≤ unitSum xs := by
  induction xs with
  | nil => decide
  | cons a xs ih =>
    change 0 ≤ 1/(a:Rat) + unitSum xs
    exact add_nonneg (div_nonneg (by decide) (by exact_mod_cast Nat.zero_le a)) ih

theorem unitSum_positive (xs : List Nat) (hn : xs ≠ [])
    (hpos : ∀ d ∈ xs, 0 < d) : 0 < unitSum xs := by
  cases xs with
  | nil => contradiction
  | cons a xs =>
    change 0 < 1/(a:Rat) + unitSum xs
    exact add_pos_of_pos_of_nonneg (div_pos (by decide) (by exact_mod_cast hpos a (by simp))) (unitSum_nonneg xs)

theorem positive_rational_grid_mass (u : Rat) (G : Nat)
    (hu : 0 < u) (hd : u.den ∣ G) (hG : 0 < G) :
    1 ≤ (G:Rat)*u := by
  have huN : 0 < u.num := Rat.num_pos.mpr hu
  have hn : (1:Int) ≤ u.num := by omega
  have hN : (1:Rat) ≤ (u.num:Rat) := by exact_mod_cast hn
  have hg : u.den ≤ G := Nat.le_of_dvd hG hd
  have hq : (u.den:Rat) ≤ (G:Rat) := by exact_mod_cast hg
  have he : (u.den:Rat)*u = (u.num:Rat) := by
    have huEq : u = (u.num:Rat)/(u.den:Rat) := by
      calc
        u = Rat.divInt u.num (u.den:Int) := (Rat.num_divInt_den u).symm
        _ = _ := by rw [Rat.divInt_eq_div];norm_cast
    calc
      (u.den:Rat)*u = (u.den:Rat)*((u.num:Rat)/(u.den:Rat)) := congrArg (fun x => (u.den:Rat)*x) huEq
      _ = (u.num:Rat) := by
        field_simp [show (u.den:Rat)≠0 by exact_mod_cast u.den_nz]
  rw [← he] at hN
  exact hN.trans (mul_le_mul_of_nonneg_right hq hu.le)

def cutLCM (xs ys : List Nat) : Nat := (listLCM xs).gcd (listLCM ys)

theorem cut_capacity (xs ys : List Nat) (hx : xs ≠ []) (hy : ys ≠ [])
    (hpx : ∀ d ∈ xs, 0 < d) (hpy : ∀ d ∈ ys, 0 < d)
    (h : unitSum (xs++ys) = 1) :
    1 ≤ (cutLCM xs ys:Rat)*unitSum xs ∧
    1 ≤ (cutLCM xs ys:Rat)*unitSum ys := by
  have hG := Nat.gcd_pos_of_pos_right (listLCM xs) (listLCM_pos ys hpy)
  have hdiv := cut_den_divides_gcd xs ys (listLCM xs) (listLCM ys)
    (listLCM_pos xs hpx) (listLCM_pos ys hpy)
    (fun d hd => ⟨hpx d hd,dvd_listLCM xs d hd⟩)
    (fun d hd => ⟨hpy d hd,dvd_listLCM ys d hd⟩) h
  have hdiv' := hdiv
  rw [split_reduced_den_equal xs ys h] at hdiv'
  exact ⟨positive_rational_grid_mass _ _ (unitSum_positive xs hx hpx) hdiv hG,
    positive_rational_grid_mass _ _ (unitSum_positive ys hy hpy) hdiv' hG⟩

theorem cut_capacity_count (xs ys : List Nat) (hx : xs ≠ []) (hy : ys ≠ [])
    (hpx : ∀ d ∈ xs, 0 < d) (hpy : ∀ d ∈ ys, 0 < d)
    (h : unitSum (xs++ys) = 1) (m : Nat) (hm : 0 < m)
    (hybound : ∀ d ∈ ys, m ≤ d) :
    m ≤ cutLCM xs ys * ys.length := by
  have cap := (cut_capacity xs ys hx hy hpx hpy h).2
  have hb : unitSum ys ≤ (ys.length:Rat)/(m:Rat) := by
    clear cap h hx hy hpx
    induction ys with
    | nil => simp [unitSum]
    | cons a ys ih =>
      have ha := hybound a (by simp)
      have htail := ih (fun d hd => hpy d (by simp [hd])) (fun d hd => hybound d (by simp [hd]))
      have hhead : (1:Rat)/(a:Rat) ≤ 1/(m:Rat) := by
        apply (div_le_div_iff₀ (by exact_mod_cast (hpy a (by simp))) (by exact_mod_cast hm)).2
        simpa using (show (m:Rat) ≤ (a:Rat) by exact_mod_cast ha)
      change 1/(a:Rat) + unitSum ys ≤ ((ys.length+1:Nat):Rat)/(m:Rat)
      rw [Nat.cast_add,Nat.cast_one,add_div,add_comm (1/(a:Rat))]
      exact add_le_add htail hhead
  have hG : (0:Rat) ≤ (cutLCM xs ys:Rat) := by exact_mod_cast Nat.zero_le _
  have he := cap.trans (mul_le_mul_of_nonneg_left hb hG)
  have hm' : (0:Rat)<(m:Rat) := by exact_mod_cast hm
  have he' : (m:Rat) ≤ (cutLCM xs ys:Rat)*(ys.length:Rat) := by
    rw [← mul_div_assoc] at he
    simpa using (le_div_iff₀ hm').mp he
  exact_mod_cast he'

#print axioms cut_capacity
#print axioms cut_capacity_count
end Erdos287
