module
public import EndpointPrimeRecurrence
public import Mathlib.Data.Nat.GCD.Basic
@[expose] public section
namespace Erdos287

/-- A terminal pair of coprime denominators has reduced denominator their product. -/
theorem coprime_pair_reduced_den (a b : Nat) (ha : 0 < a) (hb : 0 < b)
    (hc : a.Coprime b) : (unitSum [a,b]).den = a*b := by
  have hD : 0 < a*b := Nat.mul_pos ha hb
  have hsum : unitSum [a,b] = Rat.divInt ((a+b:Nat):Int) ((a*b:Nat):Int) := by
    rw [unitSum_of_common_multiple [a,b] (a*b) hD]
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
      have h₁ : a*b/a = b := Nat.mul_div_cancel_left _ ha
      have h₂ : a*b/b = a := by rw [Nat.mul_comm a b, Nat.mul_div_cancel_left _ hb]
      rw [h₁,h₂,Nat.add_comm]
    · intro d hd
      simp at hd
      rcases hd with rfl | rfl <;> assumption
    · intro d hd
      simp at hd
      rcases hd with rfl | rfl
      · exact Nat.dvd_mul_right _ _
      · exact Nat.dvd_mul_left _ _
  rw [hsum, Rat.divInt_ofNat, ← Rat.normalize_eq_mkRat hD.ne', Rat.normalize_eq]
  have hc1 : (a+b).Coprime a := (Nat.coprime_self_add_left).2 hc.symm
  have hc2 : (a+b).Coprime b := (Nat.coprime_add_self_left).2 hc
  have hc3 : (a+b).Coprime (a*b) := hc1.mul_right hc2
  change a*b / (a+b).gcd (a*b) = a*b
  rw [show (a+b).gcd (a*b) = 1 from hc3, Nat.div_one]

/-- The two terminal denominators must recur in the preceding common multiple. -/
theorem terminal_coprime_pair_cover (xs : List Nat) (a b : Nat)
    (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b)
    (hprev : ∀ d ∈ xs, 0 < d) (hs : unitSum (xs++[a,b]) = 1) :
    a*b ∣ listLCM xs := by
  have h := reduced_den_divides_common_multiple xs (listLCM xs) (listLCM_pos xs hprev)
    hprev (fun d hd => dvd_listLCM xs d hd)
  rw [split_reduced_den_equal xs [a,b] hs, coprime_pair_reduced_den a b ha hb hc] at h
  exact h

theorem consecutive_coprime (a : Nat) : a.Coprime (a+1) := by
  rw [Nat.coprime_self_add_right]
  simp

theorem even_gap_two_reduced_den (k : Nat) (hk : 0 < k) :
    (unitSum [2*k,2*(k+1)]).den = 2*k*(k+1) := by
  let D := 2*k*(k+1)
  have hD : 0 < D := by exact Nat.mul_pos (Nat.mul_pos (by decide) hk) (Nat.succ_pos _)
  have hsum : unitSum [2*k,2*(k+1)] =
      Rat.divInt ((k+(k+1):Nat):Int) (D:Int) := by
    rw [unitSum_of_common_multiple _ D hD]
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
      have h₁ : D/(2*k) = k+1 := Nat.mul_div_cancel_left _ (by omega)
      have h₂ : D/(2*(k+1)) = k := by
        dsimp [D]
        rw [show 2*k*(k+1) = (2*(k+1))*k by ac_rfl, Nat.mul_div_cancel_left _ (by omega)]
      rw [h₁,h₂,Nat.add_comm]
    · simp only [List.mem_cons, List.mem_nil_iff, or_false]
      intro d h
      rcases h with rfl | rfl <;> omega
    · simp only [List.mem_cons, List.mem_nil_iff, or_false]
      intro d h
      rcases h with rfl | rfl
      · exact Nat.dvd_mul_right _ _
      · refine ⟨k,?_⟩
        dsimp [D]
        ac_rfl
  rw [hsum, Rat.divInt_ofNat, ← Rat.normalize_eq_mkRat hD.ne', Rat.normalize_eq]
  have hc := consecutive_coprime k
  have hc1 : (k+(k+1)).Coprime k := (Nat.coprime_self_add_left).2 hc.symm
  have hc2 : (k+(k+1)).Coprime (k+1) := (Nat.coprime_add_self_left).2 hc
  have hc3 : (k+(k+1)).Coprime 2 := by
    rw [Nat.coprime_two_right]
    exact ⟨k, by omega⟩
  have hc4 : (k+(k+1)).Coprime D := (hc3.mul_right hc1).mul_right hc2
  change D / (k+(k+1)).gcd D = D
  rw [show (k+(k+1)).gcd D = 1 from hc4, Nat.div_one]

theorem gap_two_odd_coprime (a : Nat) (ha : a % 2 = 1) : a.Coprime (a+2) := by
  rw [Nat.coprime_self_add_right, Nat.coprime_two_right]
  exact ⟨a/2, by omega⟩

theorem terminal_gap_pair_cover (xs : List Nat) (a b : Nat)
    (ha : 0 < a) (hb : a < b) (hgap : b ≤ a+2)
    (hprev : ∀ d ∈ xs, 0 < d) (hs : unitSum (xs++[a,b]) = 1) :
    a ∣ listLCM xs ∧ b ∣ listLCM xs := by
  have cover := reduced_den_divides_common_multiple xs (listLCM xs)
    (listLCM_pos xs hprev) hprev (fun d hd => dvd_listLCM xs d hd)
  rw [split_reduced_den_equal xs [a,b] hs] at cover
  by_cases h : b = a+1
  · subst b
    rw [coprime_pair_reduced_den a (a+1) ha (by omega) (consecutive_coprime a)] at cover
    exact ⟨Nat.dvd_trans (Nat.dvd_mul_right _ _) cover, Nat.dvd_trans (Nat.dvd_mul_left _ _) cover⟩
  · have he : b = a+2 := by omega
    subst b
    by_cases ho : a % 2 = 1
    · rw [coprime_pair_reduced_den a (a+2) ha (by omega) (gap_two_odd_coprime a ho)] at cover
      exact ⟨Nat.dvd_trans (Nat.dvd_mul_right _ _) cover, Nat.dvd_trans (Nat.dvd_mul_left _ _) cover⟩
    · let k := a/2
      have hk : 0 < k := by dsimp [k]; omega
      have ha' : a = 2*k := by dsimp [k]; omega
      have hb' : a+2 = 2*(k+1) := by omega
      rw [ha',show 2*k+2 = 2*(k+1) by omega,even_gap_two_reduced_den k hk] at cover
      constructor
      · rw [ha']
        exact Nat.dvd_trans (Nat.dvd_mul_right _ _) cover
      · rw [hb']
        apply Nat.dvd_trans _ cover
        exact ⟨k, by ac_rfl⟩

theorem terminal_pair_prime_power_recurs (xs : List Nat) (a b p e : Nat)
    (ha : 0 < a) (hb : a < b) (hgap : b ≤ a+2)
    (hp : p.Prime) (he : 0 < e)
    (hprev : ∀ d ∈ xs, 0 < d ∧ d < a)
    (hs : unitSum (xs++[a,b]) = 1) (hdiv : p^e ∣ a ∨ p^e ∣ b) :
    ∃ d ∈ xs, p^e ∣ d := by
  have hpos : ∀ d ∈ xs, 0 < d := fun d h => (hprev d h).1
  obtain ⟨h₁,h₂⟩ := terminal_gap_pair_cover xs a b ha hb hgap hpos hs
  apply prime_power_lcm_member xs p e hp he hpos
  rcases hdiv with h | h
  · exact Nat.dvd_trans h h₁
  · exact Nat.dvd_trans h h₂

#print axioms terminal_gap_pair_cover
#print axioms terminal_pair_prime_power_recurs
#print axioms even_gap_two_reduced_den
#print axioms gap_two_odd_coprime
#print axioms coprime_pair_reduced_den
#print axioms terminal_coprime_pair_cover
end Erdos287
