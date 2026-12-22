module

public import Window

@[expose] public section

namespace Erdos287

theorem denom_append (xs ys : List Nat) :
    denom (xs++ys) = denom xs * denom ys := by
  induction xs with
  | nil => simp [denom]
  | cons a tail ih => simp [denom, ih, Nat.mul_assoc]

theorem numer_append (xs ys : List Nat) :
    numer (xs++ys) = numer xs * denom ys + denom xs * numer ys := by
  induction xs with
  | nil => simp [numer,denom]
  | cons a tail ih =>
    simp only [List.cons_append, numer, denom, denom_append, ih, Nat.mul_add, Nat.add_mul, Nat.mul_assoc]
    ac_rfl

/-- Factors of a prefix denominator that survive cancellation against the
    suffix denominator must divide the prefix numerator. -/
theorem split_gcd_divides_numerator (xs ys : List Nat)
    (hpx : ∀ d ∈ xs, 0 < d) (hpy : ∀ d ∈ ys, 0 < d)
    (he : unitSum (xs++ys) = 1) :
    denom xs / (denom xs).gcd (denom ys) ∣ numer xs := by
  let A := denom xs
  let B := denom ys
  let g := A.gcd B
  have hA : 0 < A := denom_pos xs hpx
  have hB : 0 < B := denom_pos ys hpy
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ hB
  have gx : g ∣ A := Nat.gcd_dvd_left _ _
  have gy : g ∣ B := Nat.gcd_dvd_right _ _
  have he' := (unitSum_one_iff _ (fun d hd => by
    rcases List.mem_append.mp hd with hd | hd
    · exact hpx d hd
    · exact hpy d hd)).mp he
  rw [numer_append, denom_append] at he'
  change numer xs * B + A * numer ys = A*B at he'
  have hdiv : A ∣ numer xs * B := by
    apply (Nat.dvd_add_iff_left (Nat.dvd_mul_right A (numer ys))).mpr
    rw [he']
    exact Nat.dvd_mul_right A B
  have hc : (A/g).Coprime (B/g) := by
    change (A/g).gcd (B/g) = 1
    rw [Nat.gcd_div gx gy]
    exact Nat.div_self hg
  have hcancel : A/g ∣ (B/g)*numer xs := by
    apply Nat.dvd_of_mul_dvd_mul_left hg
    rw [Nat.mul_comm g (A/g), Nat.div_mul_cancel gx, ← Nat.mul_assoc,
      Nat.mul_comm g (B/g), Nat.div_mul_cancel gy, Nat.mul_comm]
    exact hdiv
  exact hc.dvd_of_dvd_mul_left hcancel

#print axioms split_gcd_divides_numerator

/-- A positive proper split must share a factor between its denominator products. -/
theorem split_not_coprime (xs ys : List Nat)
    (hpx : ∀ d ∈ xs, 0 < d) (hpy : ∀ d ∈ ys, 0 < d)
    (hx : 0 < numer xs) (hy : 0 < numer ys)
    (he : unitSum (xs++ys) = 1) : ¬ (denom xs).Coprime (denom ys) := by
  intro hc
  have hx' := split_gcd_divides_numerator xs ys hpx hpy he
  change (denom xs).gcd (denom ys) = 1 at hc
  rw [hc,Nat.div_one] at hx'
  have hl := Nat.le_of_dvd hx hx'
  have he' := (unitSum_one_iff _ (fun d hd => by
    rcases List.mem_append.mp hd with hd | hd
    · exact hpx d hd
    · exact hpy d hd)).mp he
  rw [numer_append,denom_append] at he'
  have hh := Nat.mul_le_mul_right (denom ys) hl
  have hp := Nat.mul_pos (denom_pos xs hpx) hy
  omega

#print axioms split_not_coprime

theorem unitSum_append (xs ys : List Nat) : unitSum (xs++ys) = unitSum xs + unitSum ys := by
  induction xs with
  | nil => change unitSum ys = 0 + unitSum ys; rw [Rat.zero_add]
  | cons a tail ih =>
    change 1 / (a : Rat) + unitSum (tail++ys) =
      (1 / (a : Rat) + unitSum tail) + unitSum ys
    rw [ih, Rat.add_assoc]

theorem complement_den_dvd (u v : Rat) (h : u + v = 1) : v.den ∣ u.den := by
  have hv : v = 1 - u := by
    calc
      v = (u+v) + (-u) := by
        rw [Rat.add_assoc, Rat.add_comm v (-u), ← Rat.add_assoc, Rat.add_neg_cancel, Rat.zero_add]
      _ = 1 - u := by rw [h, Rat.sub_eq_add_neg]
  rw [hv, Rat.sub_def, Rat.normalize_eq]
  let k := ((1 : Rat).num * (u.den : Int) - u.num * ((1 : Rat).den : Int)).natAbs
  change (1 * u.den) / k.gcd (1 * u.den) ∣ u.den
  simp only [Nat.one_mul]
  exact ⟨k.gcd u.den, (Nat.div_mul_cancel (Nat.gcd_dvd_right k u.den)).symm⟩

theorem complementary_reduced_den (u v : Rat) (h : u + v = 1) : u.den = v.den :=
  Nat.dvd_antisymm (complement_den_dvd v u (by rwa [Rat.add_comm])) (complement_den_dvd u v h)

theorem split_reduced_den_equal (xs ys : List Nat) (h : unitSum (xs++ys) = 1) :
    (unitSum xs).den = (unitSum ys).den :=
  complementary_reduced_den _ _ ((unitSum_append xs ys) ▸ h)

#print axioms split_reduced_den_equal

theorem unitSum_of_common_multiple (xs : List Nat) (D : Nat) (hD : 0 < D)
    (hp : ∀ d ∈ xs, 0 < d) (hd : ∀ d ∈ xs, d ∣ D) :
    unitSum xs = Rat.divInt (((xs.map (fun d => D/d)).sum : Nat) : Int) (D : Int) := by
  rw [unitSum_divInt xs hp]
  apply (Rat.divInt_eq_divInt_iff (Int.ofNat_ne_zero.mpr (Nat.ne_of_gt (denom_pos xs hp)))
    (Int.ofNat_ne_zero.mpr (Nat.ne_of_gt hD))).mpr
  rw [← Int.natCast_mul, ← Int.natCast_mul]
  exact congrArg Int.ofNat (by
    simpa only [Nat.mul_comm] using (common_multiple_cross D xs hd).symm)

theorem reduced_den_divides_common_multiple (xs : List Nat) (D : Nat) (hD : 0 < D)
    (hp : ∀ d ∈ xs, 0 < d) (hd : ∀ d ∈ xs, d ∣ D) :
    (unitSum xs).den ∣ D := by
  rw [unitSum_of_common_multiple xs D hD hp hd, Rat.divInt_ofNat]
  rw [← Rat.normalize_eq_mkRat (Nat.ne_of_gt hD)]
  rw [Rat.normalize_eq]
  exact ⟨_, (Nat.div_mul_cancel (Nat.gcd_dvd_right _ D)).symm⟩

theorem cut_den_divides_gcd (xs ys : List Nat) (A B : Nat)
    (hA : 0 < A) (hB : 0 < B)
    (hx : ∀ x ∈ xs, 0 < x ∧ x ∣ A) (hy : ∀ y ∈ ys, 0 < y ∧ y ∣ B)
    (he : unitSum (xs++ys) = 1) :
    (unitSum xs).den ∣ A.gcd B := by
  apply Nat.dvd_gcd
  · exact reduced_den_divides_common_multiple xs A hA
      (fun a ha => (hx a ha).1) (fun a ha => (hx a ha).2)
  · rw [split_reduced_den_equal xs ys he]
    exact reduced_den_divides_common_multiple ys B hB
      (fun a ha => (hy a ha).1) (fun a ha => (hy a ha).2)

#print axioms cut_den_divides_gcd

/-- The prefix must land on the exact grid determined by the two covers. -/
theorem cut_sum_on_gcd_grid (xs ys : List Nat) (A B : Nat)
    (hA : 0 < A) (hB : 0 < B)
    (hx : ∀ x ∈ xs, 0 < x ∧ x ∣ A) (hy : ∀ y ∈ ys, 0 < y ∧ y ∣ B)
    (he : unitSum (xs++ys) = 1) :
    ∃ z : Int, unitSum xs = Rat.divInt z (A.gcd B : Int) := by
  let u := unitSum xs
  obtain ⟨k,hk⟩ := cut_den_divides_gcd xs ys A B hA hB hx hy he
  change A.gcd B = u.den * k at hk
  refine ⟨u.num * (k : Int), ?_⟩
  change u = Rat.divInt _ _
  refine (Rat.num_divInt_den u).symm.trans ?_
  apply (Rat.divInt_eq_divInt_iff (Int.ofNat_ne_zero.mpr u.den_nz)
    (Int.ofNat_ne_zero.mpr (Nat.ne_of_gt (Nat.gcd_pos_of_pos_right A hB)))).mpr
  rw [hk, Int.natCast_mul]
  ac_rfl

#print axioms cut_sum_on_gcd_grid
end Erdos287
