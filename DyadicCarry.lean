module

public import OddUnitSumModEight

@[expose] public section

namespace Erdos287

/-- After clearing by s*h*A, the term with denominator s*u contributes
h*A*u mod 8 when u is odd and divides A. Thus one uses the odd part
itself for the inverse, even across different valuation layers. -/
theorem cleared_odd_part_mod8 (s h A u : Nat)
    (hs : 0 < s) (huOdd : u % 2 = 1) (hdiv : u ∣ A) :
    ((s*h*A)/(s*u))%8 = (h*A*u)%8 := by
  have hD : (s*u) ∣ s*h*A := by
    have hh := Nat.mul_dvd_mul_left s (Nat.dvd_mul_left_of_dvd hdiv h)
    simpa [Nat.mul_assoc] using hh
  let z := (s*h*A)/(s*u)
  have hz : z*u = h*A := by
    have hh := Nat.div_mul_cancel hD
    change z*(s*u) = s*h*A at hh
    apply Nat.eq_of_mul_eq_mul_left hs
    calc
      s*(z*u) = z*(s*u) := by ac_rfl
      _ = s*h*A := hh
      _ = s*(h*A) := by ac_rfl
  change z%8 = (h*A*u)%8
  calc
    z%8 = (z*(u*u))%8 := by
      rw [Nat.mul_mod z (u*u) 8,odd_square_mod8 u huOdd,Nat.mul_one,Nat.mod_mod]
    _ = (h*A*u)%8 := by rw [← Nat.mul_assoc,hz]

private theorem sum_map_mod (m : Nat) (xs : List Nat) (f g : Nat → Nat)
    (hh : ∀ d ∈ xs, f d % m = g d % m) :
    (xs.map f).sum % m = (xs.map g).sum % m := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [Nat.add_mod (f a) _, Nat.add_mod (g a) _, hh a (by simp),
      ih (by intro d hd; exact hh d (by simp [hd]))]

private theorem factor_sum (A : Nat) (xs : List Nat) (f : Nat → Nat) :
    (xs.map (fun d => A*f d)).sum = A*(xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons a as ih => simp [ih,Nat.mul_add]

/-- A full cleared-sum rule: on an interval capped at P, assign each
denominator its odd part times the ratio of the two powers of two.
The resulting total is zero modulo 8 if 8 divides P. -/
theorem dyadic_odd_weight_sum_mod8 (P A : Nat) (xs : List Nat)
    (s h u : Nat → Nat) (hA : A%2=1) (hP : P%8=0)
    (hpos : ∀ d ∈ xs, 0 < s d)
    (hdata : ∀ d ∈ xs, d = s d*u d ∧ P = s d*h d ∧ u d%2=1 ∧ u d ∣ A)
    (he : numer xs = denom xs) :
    (xs.map (fun d => h d*u d)).sum % 8 = 0 := by
  let D := P*A
  have hv : ∀ d ∈ xs, d ∣ D := by
    intro d hd
    obtain ⟨hd',hp',_,hu⟩ := hdata d hd
    dsimp [D]
    rw [hd', hp',Nat.mul_assoc]
    exact Nat.mul_dvd_mul_left _ (Nat.dvd_mul_left_of_dvd hu _)
  have hpos' : ∀ d ∈ xs, 0 < d := by
    intro d hd
    obtain ⟨eq,_,ho,_⟩ := hdata d hd
    rw [eq]
    exact Nat.mul_pos (hpos d hd) (by omega)
  have hw : ∀ d ∈ xs, (D/d)%8 = (A*(h d*u d))%8 := by
    intro d hd
    obtain ⟨hd',hp',hodd,hud⟩ := hdata d hd
    have hc := cleared_odd_part_mod8 (s d) (h d) A (u d) (hpos d hd) hodd hud
    change ((P*A)/d)%8 = (A*(h d*u d))%8
    calc
      ((P*A)/d)%8 = ((s d*h d*A)/(s d*u d))%8 :=
        by rw [← hp', ← hd']
      _ = (h d*A*u d)%8 := hc
      _ = (A*(h d*u d))%8 := by rw [Nat.mul_comm (h d) A,Nat.mul_assoc]

  have hs := sum_map_mod 8 xs _ _ hw
  rw [sum_div_eq_of_cleared D xs hpos' hv he, factor_sum A xs] at hs
  have hD : D%8 = 0 := by change (P*A)%8 = 0; rw [Nat.mul_mod P A 8,hP,Nat.zero_mul]
  rw [hD] at hs
  let z := (xs.map (fun d => h d*u d)).sum
  have hAz : (A*z)%8=0 := hs.symm
  calc
    z%8 = ((A*A)*z)%8 := by rw [Nat.mul_mod,odd_square_mod8 A hA,Nat.one_mul,Nat.mod_mod]
    _ = (A*(A*z))%8 := by rw [Nat.mul_assoc]
    _ = 0 := by rw [Nat.mul_mod A (A*z) 8,hAz,Nat.mul_zero]

/-- A modulo-eight witness on the three highest layers fixes third-layer
parity from the two higher layers. Use Int to preserve a signed middle sum. -/
theorem three_layer_carry (x B C : Int)
    (h : (4*x + 2*B + 4*C) % 8 = 0) :
    B % 2 = 0 ∧ C % 2 = (x+B/2)%2 := by
  omega

/-- With the linked pair and middle-layer selections fixed, flipping the
third-layer parity toggles feasibility. -/
theorem third_layer_parity_exclusive (x B C : Int)
    (h : (4*x + 2*B + 4*C) % 8 = 0) :
    (4*x+2*B+4*(C+1))%8 ≠ 0 := by
  omega

/-- Once the three layer contributions have been identified, the original
unit sum enforces the carry relation without rearranging its denominators.
The middle layer is written as a positive-minus-negative count. -/
theorem dyadic_three_layers_of_unit_sum (P A : Nat) (xs : List Nat)
    (s h u : Nat → Nat) (hA : A%2=1) (hP : P%8=0)
    (hpos : ∀ d ∈ xs, 0 < s d)
    (hdata : ∀ d ∈ xs, d = s d*u d ∧ P = s d*h d ∧ u d%2=1 ∧ u d ∣ A)
    (he : numer xs = denom xs) (x pos neg C : Nat)
    (hcount : (xs.map (fun d => h d*u d)).sum % 8 =
      (4*x + 2*pos + 6*neg + 4*C) % 8) :
    ((pos:Int)-neg) % 2 = 0 ∧
      (C:Int)%2 = ((x:Int) + ((pos:Int)-neg)/2)%2 := by
  have htot := dyadic_odd_weight_sum_mod8 P A xs s h u hA hP hpos hdata he
  rw [hcount] at htot
  apply three_layer_carry (x:Int) ((pos:Int)-neg) (C:Int)
  omega

#print axioms dyadic_three_layers_of_unit_sum
#print axioms cleared_odd_part_mod8
#print axioms dyadic_odd_weight_sum_mod8
#print axioms three_layer_carry
#print axioms third_layer_parity_exclusive
end Erdos287
