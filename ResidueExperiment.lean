module

public import Std

@[expose] public section


namespace Erdos287

/-- Unreduced denominator and numerator of the sum of unit fractions. -/
def denom : List Nat → Nat
  | [] => 1
  | a :: xs => a * denom xs

def numer : List Nat → Nat
  | [] => 0
  | a :: xs => denom xs + a * numer xs

private theorem mul_odd {a b : Nat} (ha : a % 2 = 1) (hb : b % 2 = 1) :
    (a * b) % 2 = 1 := by rw [Nat.mul_mod, ha, hb]

private theorem mul_even_left {a b : Nat} (ha : a % 2 = 0) :
    (a * b) % 2 = 0 := by rw [Nat.mul_mod, ha]; simp

private theorem mul_even_right {a b : Nat} (hb : b % 2 = 0) :
    (a * b) % 2 = 0 := by rw [Nat.mul_comm]; exact mul_even_left hb

theorem odd_denom_of_all_odd (xs : List Nat) (h : ∀ a ∈ xs, a % 2 = 1) :
    denom xs % 2 = 1 := by
  induction xs with
  | nil => decide
  | cons a xs ih =>
    exact mul_odd (h a (by simp)) (ih (by intro b hb; exact h b (by simp [hb])))

/-- Exactly one even denominator forces the cleared numerator odd and denominator even. -/
theorem parity_of_one_even (xs : List Nat)
    (h : (xs.filter (fun a => a % 2 == 0)).length = 1) :
    numer xs % 2 = 1 ∧ denom xs % 2 = 0 := by
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
    by_cases he : a % 2 = 0
    · have hf : (xs.filter (fun a => a % 2 == 0)).length = 0 := by
        simpa [List.filter, he] using h
      have ho : ∀ b ∈ xs, b % 2 = 1 := by
        intro b hb
        have hn : xs.filter (fun a => a % 2 == 0) = [] := List.length_eq_zero_iff.mp hf
        by_cases hc : b % 2 = 1
        · exact hc
        ·
          have hz : b % 2 = 0 := by omega
          have hm : b ∈ xs.filter (fun a => a % 2 == 0) := by simp [hb, hz]
          simp [hn] at hm
      constructor
      · simp only [numer, Nat.add_mod (denom xs) (a * numer xs) 2,
          odd_denom_of_all_odd xs ho, mul_even_left (b := numer xs) he]
      · exact mul_even_left he
    · have ha : a % 2 = 1 := by omega
      have hs : (xs.filter (fun a => a % 2 == 0)).length = 1 := by
        simpa [List.filter, ha] using h
      obtain ⟨hn, hd⟩ := ih hs
      constructor
      · simp only [numer, Nat.add_mod (denom xs) (a * numer xs) 2, hd,
          mul_odd ha hn]
      · exact mul_even_right hd

theorem no_sum_one_with_one_even (xs : List Nat)
    (h : (xs.filter (fun a => a % 2 == 0)).length = 1) :
    numer xs ≠ denom xs := by
  obtain ⟨hn, hd⟩ := parity_of_one_even xs h
  intro eq
  rw [eq, hd] at hn
  contradiction

/-- A list of residues whose sum has exactly one nonzero contribution cannot sum
    to zero modulo m. Intended for quotients of a common denominator. -/
theorem single_nonzero_residue (m : Nat) (xs : List Nat)
    (h : (xs.filter (fun a => a % m != 0)).length = 1) :
    xs.sum % m ≠ 0 := by
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
    by_cases ha : a % m = 0
    · have ht : (xs.filter (fun a => a % m != 0)).length = 1 := by
        simpa [List.filter, ha] using h
      simp [List.sum_cons, Nat.add_mod a xs.sum m, ha, ih ht]
    · have ht : xs.filter (fun a => a % m != 0) = [] := by
        have hb : (a % m != 0) = true := bne_iff_ne.mpr ha
        apply List.length_eq_zero_iff.mp
        simpa [List.filter, hb, Nat.succ_eq_add_one] using h
      have hz : ∀ b ∈ xs, b % m = 0 := by
        intro b hb
        by_cases he : b % m = 0
        · exact he
        · have hm : b ∈ xs.filter (fun a => a % m != 0) := by simp [hb, he]
          simp [ht] at hm
      have hs : ∀ ys : List Nat, (∀ b ∈ ys, b % m = 0) → ys.sum % m = 0 := by
        intro ys
        induction ys with
        | nil => simp
        | cons b ys ih' =>
          intro hy
          rw [List.sum_cons, Nat.add_mod, hy b (by simp),
            ih' (by intro c hc; exact hy c (by simp [hc]))]
          simp
      simp [List.sum_cons, Nat.add_mod a xs.sum m, hs xs hz, ha]

theorem common_denominator_obstruction (m D : Nat) (xs : List Nat)
    (hd : D % m = 0)
    (h : ((xs.map (fun a => D / a)).filter (fun q => q % m != 0)).length = 1) :
    (xs.map (fun a => D / a)).sum ≠ D := by
  intro he
  exact single_nonzero_residue m _ h (by rw [he, hd])

/-- Strictly increasing denominators with each consecutive gap at most 2. -/
def smallGaps : List Nat → Prop
  | [] | [_] => True
  | a :: b :: xs => a < b ∧ b ≤ a + 2 ∧ smallGaps (b :: xs)

/-- Counterexample to the gap conjecture, expressed after clearing denominators. -/
def Counterexample (xs : List Nat) : Prop :=
  2 ≤ xs.length ∧ (∀ a ∈ xs, 1 < a) ∧ smallGaps xs ∧ numer xs = denom xs

theorem counterexample_not_one_even (xs : List Nat) (hc : Counterexample xs) :
    (xs.filter (fun a => a % 2 == 0)).length ≠ 1 :=
  fun he => no_sum_one_with_one_even xs he hc.2.2.2

theorem sharp_example :
    numer [2, 3, 6] = denom [2, 3, 6] ∧ ¬ smallGaps [2, 3, 6] := by
  constructor
  · decide
  · simp [smallGaps]

/-- Filtering out zero residues does not change the sum modulo m. -/
theorem sum_filter_nonzero_mod (m : Nat) (xs : List Nat) :
    (xs.filter (fun a => a % m != 0)).sum % m = xs.sum % m := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    by_cases h : a % m = 0
    · simp only [List.filter_cons, h, bne_self_eq_false, Bool.false_eq_true,
        if_false, List.sum_cons]
      rw [Nat.add_mod a xs.sum m, h, Nat.zero_add, Nat.mod_mod, ih]
    · have hb : (a % m != 0) = true := bne_iff_ne.mpr h
      simp only [List.filter_cons, hb, if_true, List.sum_cons]
      rw [Nat.add_mod a (xs.filter _).sum m, Nat.add_mod a xs.sum m, ih]

/-- The modular obstruction with an arbitrary number of surviving terms. -/
theorem exact_residue_obstruction (m D : Nat) (xs : List Nat)
    (hd : D % m = 0)
    (h : (((xs.map (fun a => D / a)).filter (fun q => q % m != 0)).sum % m) ≠ 0) :
    (xs.map (fun a => D / a)).sum ≠ D := by
  rw [sum_filter_nonzero_mod] at h
  intro he
  exact h (by rw [he, hd])

/-- Sums of all nonempty choices of positions of a list. -/
def nonemptySums : List Nat → List Nat
  | [] => []
  | a :: xs => a :: (nonemptySums xs ++ (nonemptySums xs).map (a + ·))

theorem sum_mem_nonemptySums {xs ys : List Nat} (h : xs.Sublist ys) (hn : xs ≠ []) :
    xs.sum ∈ nonemptySums ys := by
  induction h with
  | slnil => exact (hn rfl).elim
  | cons a h ih => simp [nonemptySums, ih hn]
  | @cons_cons l₁ l₂ a h ih =>
    by_cases he : l₁ = []
    · subst l₁
      simp [nonemptySums]
    · have ht := ih he
      simp only [nonemptySums, List.sum_cons, List.mem_cons, List.mem_append,
        List.mem_map]
      exact Or.inr (Or.inr ⟨l₁.sum, ht, rfl⟩)

/-- Soundness: no nonempty selection from the eligible list can cancel. -/
theorem subset_residue_obstruction (m : Nat) (eligible selected : List Nat)
    (hc : ∀ n ∈ nonemptySums eligible, n % m ≠ 0)
    (hs : selected.Sublist eligible) (hn : selected ≠ []) : selected.sum % m ≠ 0 :=
  hc _ (sum_mem_nonemptySums hs hn)

/-- A certificate can beat the sufficient bound “all positive weights sum to less
    than the modulus”: these weights sum to 11 but have no zero subset mod 7. -/
theorem residue_example (xs : List Nat) (h : xs.Sublist [6, 3, 2]) (hn : xs ≠ []) :
    xs.sum % 7 ≠ 0 := by
  have hc : ∀ x ∈ nonemptySums [6, 3, 2], x % 7 ≠ 0 := by decide
  exact hc _ (sum_mem_nonemptySums h hn)

/-- Exclude a mandatory denominator using its label, not a potentially repeated residue. -/
theorem mandatory_residue_obstruction (m D endpoint : Nat) (rest xs : List Nat)
    (hd : D % m = 0) (he : D / endpoint % m ≠ 0)
    (hn : endpoint ∉ rest) (hm : endpoint ∈ xs)
    (hs : xs.Sublist (endpoint :: rest))
    (hc : ∀ n ∈ (0 :: nonemptySums
      ((rest.map (fun d => D / d)).filter (fun q => q % m != 0))),
      ((D / endpoint) + n) % m ≠ 0) :
    (xs.map (fun d => D / d)).sum ≠ D := by
  rcases List.sublist_cons_iff.mp hs with ht | ⟨tail, rfl, ht⟩
  · exact (hn (ht.mem hm)).elim
  · apply exact_residue_obstruction m D _ hd
    have hb : (D / endpoint % m != 0) = true := bne_iff_ne.mpr he
    simp only [List.map_cons, List.filter_cons, hb, if_true, List.sum_cons]
    apply hc
    let ys := (tail.map (fun d => D / d)).filter (fun q => q % m != 0)
    change ys.sum ∈ _
    by_cases hz : ys = []
    · simp [hz]
    · have hsub := (ht.map (fun d => D / d)).filter (fun q => q % m != 0)
      exact List.mem_cons.mpr (Or.inr (sum_mem_nonemptySums hsub hz))

-- The common multiple is introduced through the exact integer identity,
-- not via the product modulus (which would retain too many powers of 11).
def rest44 : List Nat := (List.range' 2 42).reverse

theorem cleared_endpoint44 (xs : List Nat)
    (hm : 44 ∈ xs) (hs : xs.Sublist (44 :: rest44)) :
    (xs.map (fun d => 9419588158802421600 / d)).sum ≠ 9419588158802421600 := by
  apply mandatory_residue_obstruction 11 9419588158802421600 44 rest44 xs
  · decide
  · decide
  · decide
  · exact hm
  · exact hs
  · decide

/-- Both cross-products represent the same sum over an arbitrary common multiple. -/
theorem common_multiple_cross (D : Nat) (xs : List Nat)
    (hd : ∀ d ∈ xs, d ∣ D) :
    denom xs * (xs.map (fun d => D / d)).sum = D * numer xs := by
  induction xs with
  | nil => simp [denom, numer]
  | cons a tail ih =>
    have ha : a ∣ D := hd a (by simp)
    have ht := ih (fun d hm => hd d (List.mem_cons_of_mem _ hm))
    simp only [denom, numer, List.map_cons, List.sum_cons, Nat.mul_add]
    congr 1
    · calc
        a * denom tail * (D / a) = denom tail * (D / a * a) := by ac_rfl
        _ = D * denom tail := by rw [Nat.div_mul_cancel ha, Nat.mul_comm]
    · calc
        a * denom tail * (List.map (fun d => D / d) tail).sum =
            a * (denom tail * (List.map (fun d => D / d) tail).sum) :=
          Nat.mul_assoc _ _ _
        _ = D * (a * numer tail) := by rw [ht, Nat.mul_left_comm]

theorem denom_pos (xs : List Nat) (hp : ∀ d ∈ xs, 0 < d) : 0 < denom xs := by
  induction xs with
  | nil => decide
  | cons a tail ih =>
    exact Nat.mul_pos (hp a (by simp)) (ih (fun d h => hp d (List.mem_cons_of_mem _ h)))

/-- Transfer the counterexample identity to any common multiple. -/
theorem sum_div_eq_of_cleared (D : Nat) (xs : List Nat)
    (hp : ∀ d ∈ xs, 0 < d) (hd : ∀ d ∈ xs, d ∣ D)
    (he : numer xs = denom xs) : (xs.map (fun d => D / d)).sum = D := by
  apply Nat.mul_left_cancel (denom_pos xs hp)
  rw [common_multiple_cross D xs hd, he, Nat.mul_comm]

/-- Regression: an ordered selection from 2..44 ending at 44 is not a sum to 1.
    The input list is written in descending order for endpoint matching. -/
theorem no_cleared_sum_endpoint44 (xs : List Nat)
    (hm : 44 ∈ xs) (hs : xs.Sublist (44 :: rest44)) : numer xs ≠ denom xs := by
  have hp : ∀ d ∈ (44 :: rest44), 0 < d := by decide
  have hd : ∀ d ∈ (44 :: rest44), d ∣ 9419588158802421600 := by decide
  intro he
  exact cleared_endpoint44 xs hm hs
    (sum_div_eq_of_cleared _ xs (fun d h => hp d (hs.mem h)) (fun d h => hd d (hs.mem h)) he)

#print axioms common_multiple_cross
#print axioms no_cleared_sum_endpoint44
/-- Two adjacent omissions between selected terms contradict the gap bound. -/
theorem no_internal_two_omissions (xs : List Nat) (x : Nat)
    (hg : smallGaps xs) (hl : ∃ a ∈ xs, a < x)
    (hr : ∃ b ∈ xs, x + 1 < b)
    (h0 : x ∉ xs) (h1 : x + 1 ∉ xs) : False := by
  induction xs with
  | nil => simp at hl
  | cons a tail ih =>
    cases tail with
    | nil =>
      obtain ⟨b, hb, hb'⟩ := hl
      obtain ⟨c, hc, hc'⟩ := hr
      simp at hb hc
      omega
    | cons b ys =>
      change a < b ∧ b ≤ a + 2 ∧ smallGaps (b :: ys) at hg
      have hb : b ∈ b :: ys := by simp
      have ha : a ∈ a :: b :: ys := by simp
      have hv : b ≠ x := fun e => h0 (by subst b; simp)
      have hw : b ≠ x + 1 := fun e => h1 (by subst b; simp)
      by_cases hbx : b < x
      · apply ih hg.2.2 ⟨b, hb, hbx⟩
        · obtain ⟨c, hc, hc'⟩ := hr
          rcases List.mem_cons.mp hc with rfl | ht
          · omega
          · exact ⟨c, ht, hc'⟩
        · exact fun hx => h0 (List.mem_cons_of_mem _ hx)
        · exact fun hx => h1 (List.mem_cons_of_mem _ hx)
      · have hab : a ≥ x := by omega
        obtain ⟨c, hc, hc'⟩ := hl
        rcases List.mem_cons.mp hc with rfl | ht
        · omega
        · exact ih hg.2.2 ⟨c, ht, hc'⟩
            (by
              obtain ⟨d, hd, hd'⟩ := hr
              rcases List.mem_cons.mp hd with rfl | ht'
              · exact ⟨b, hb, by omega⟩
              · exact ⟨d, ht', hd'⟩)
            (fun hx => h0 (List.mem_cons_of_mem _ hx))
            (fun hx => h1 (List.mem_cons_of_mem _ hx))

/-- Enumerate choices while retaining the identity of every denominator. -/
def choices (xs : List Nat) : List (List Nat) :=
  match xs with
  | [] => [[]]
  | a :: tail =>
    let r := choices tail
    r ++ r.map (a :: ·)

theorem mem_choices_of_sublist {xs dom : List Nat} (h : xs.Sublist dom) :
    xs ∈ choices dom := by
  induction h with
  | slnil => simp [choices]
  | cons a h ih => simp [choices, ih]
  | cons_cons a h ih =>
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨_, ih, rfl⟩))

def layer (D m : Nat) (xs : List Nat) : List Nat :=
  xs.filter (fun d => D / d % m != 0)

def layerSum (D : Nat) (xs : List Nat) := (xs.map (fun d => D / d)).sum

theorem layer_sum_zero (D m : Nat) (xs : List Nat)
    (hd : D % m = 0) (he : layerSum D xs = D) :
    layerSum D (layer D m xs) % m = 0 := by
  unfold layerSum layer at *
  have hf := List.filter_map (p := fun q : Nat => q % m != 0)
    (f := fun d : Nat => D / d) (l := xs)
  simp only [Function.comp_def] at hf
  rw [← hf, sum_filter_nonzero_mod, he, hd]

set_option maxRecDepth 2048 in
/-- Two prime layers conflict: mod 5 forces 35 in, mod 7 forces it out.
    This small fixed interval tests composition, not a new numerical range. -/
theorem incompatible_layers_26_40 (xs : List Nat)
    (hs : xs.Sublist (List.range' 26 15)) (hm : 40 ∈ xs) : numer xs ≠ denom xs := by
  intro he
  let D := 46460273539680
  have hp : ∀ d ∈ List.range' 26 15, 0 < d := by decide
  have hd : ∀ d ∈ List.range' 26 15, d ∣ D := by decide
  have hsum := sum_div_eq_of_cleared D xs (fun d h => hp d (hs.mem h))
    (fun d h => hd d (hs.mem h)) he
  have hdom5 : layer D 5 (List.range' 26 15) = [30,35,40] := by decide
  have hsub5 : (layer D 5 xs).Sublist (layer D 5 (List.range' 26 15)) :=
    hs.filter (fun d => D / d % 5 != 0)
  rw [hdom5] at hsub5
  have h5 := mem_choices_of_sublist hsub5
  have hdom7 : layer D 7 (List.range' 26 15) = [28,35] := by decide
  have hsub7 : (layer D 7 xs).Sublist (layer D 7 (List.range' 26 15)) :=
    hs.filter (fun d => D / d % 7 != 0)
  rw [hdom7] at hsub7
  have h7 := mem_choices_of_sublist hsub7
  have h40 : 40 ∈ layer D 5 xs := List.mem_filter.mpr ⟨hm, by decide⟩
  have cert5 : ∀ ys ∈ choices [30,35,40],
      40 ∈ ys → layerSum D ys % 5 = 0 → 35 ∈ ys := by decide
  have cert7 : ∀ ys ∈ choices [28,35],
      layerSum D ys % 7 = 0 → 35 ∉ ys := by decide
  have h35 := cert5 _ h5 h40 (layer_sum_zero D 5 xs (by decide) hsum)
  have h35' : 35 ∈ layer D 7 xs :=
    List.mem_filter.mpr ⟨(List.mem_filter.mp h35).1, by decide⟩
  exact cert7 _ h7 (layer_sum_zero D 7 xs (by decide) hsum) h35'

/-- If every zero-sum choice omits a label, the representation omits it too. -/
theorem omit_of_layer_certificate (D m d : Nat) (xs dom : List Nat)
    (hs : xs.Sublist dom) (hm : D % m = 0)
    (hv : D / d % m ≠ 0) (he : layerSum D xs = D)
    (hc : ∀ ys ∈ choices (layer D m dom), layerSum D ys % m = 0 → d ∉ ys) :
    d ∉ xs := by
  intro h
  have hsub : (layer D m xs).Sublist (layer D m dom) :=
    hs.filter (fun a => D / a % m != 0)
  exact hc _ (mem_choices_of_sublist hsub) (layer_sum_zero D m xs hm he)
    (List.mem_filter.mpr ⟨h, bne_iff_ne.mpr hv⟩)

/-- A pair of independent modular certificates excludes an entire candidate
    interval, provided both forced omissions lie strictly inside the endpoints.
    The moduli and the common multiple may come from outside Lean; the theorem
    checks the exact required conditions. -/
theorem two_layer_gap_obstruction (D m n x : Nat) (xs dom : List Nat)
    (hs : xs.Sublist dom) (hg : smallGaps xs)
    (hl : ∃ a ∈ xs, a < x) (hr : ∃ b ∈ xs, x + 1 < b)
    (hpos : ∀ d ∈ dom, 0 < d) (hdiv : ∀ d ∈ dom, d ∣ D)
    (hm : D % m = 0) (hn : D % n = 0)
    (hx : D / x % m ≠ 0) (hx' : D / (x + 1) % n ≠ 0)
    (hc : ∀ ys ∈ choices (layer D m dom), layerSum D ys % m = 0 → x ∉ ys)
    (hc' : ∀ ys ∈ choices (layer D n dom), layerSum D ys % n = 0 → x + 1 ∉ ys) :
    numer xs ≠ denom xs := by
  intro he
  have he' : layerSum D xs = D := sum_div_eq_of_cleared D xs
    (fun d h => hpos d (hs.mem h)) (fun d h => hdiv d (hs.mem h)) he
  exact no_internal_two_omissions xs x hg hl hr
    (omit_of_layer_certificate D m x xs dom hs hm hx he' hc)
    (omit_of_layer_certificate D n (x+1) xs dom hs hn hx' he' hc')

/-- It suffices to have no nonempty cancelling choice on either layer.
    The empty choice is allowed and contains neither forbidden denominator. -/
theorem two_zero_free_layers (D m n x : Nat) (xs dom : List Nat)
    (hs : xs.Sublist dom) (hg : smallGaps xs)
    (hl : ∃ a ∈ xs, a < x) (hr : ∃ b ∈ xs, x + 1 < b)
    (hpos : ∀ d ∈ dom, 0 < d) (hdiv : ∀ d ∈ dom, d ∣ D)
    (hm : D % m = 0) (hn : D % n = 0)
    (hx : D / x % m ≠ 0) (hx' : D / (x + 1) % n ≠ 0)
    (hc : ∀ ys ∈ choices (layer D m dom), ys ≠ [] → layerSum D ys % m ≠ 0)
    (hc' : ∀ ys ∈ choices (layer D n dom), ys ≠ [] → layerSum D ys % n ≠ 0) :
    numer xs ≠ denom xs := by
  refine two_layer_gap_obstruction D m n x xs dom hs hg hl hr hpos hdiv
    hm hn hx hx' ?_ ?_
  · intro ys hy hz hmem
    exact hc ys hy (by intro h; simp [h] at hmem) hz
  · intro ys hy hz hmem
    exact hc' ys hy (by intro h; simp [h] at hmem) hz

#print axioms two_zero_free_layers
#print axioms two_layer_gap_obstruction
#print axioms incompatible_layers_26_40
#print axioms no_internal_two_omissions
#print axioms cleared_endpoint44
#print axioms mandatory_residue_obstruction
#print axioms exact_residue_obstruction
#print axioms residue_example

#print axioms counterexample_not_one_even
#print axioms sharp_example
#print axioms no_sum_one_with_one_even
#print axioms common_denominator_obstruction
end Erdos287
