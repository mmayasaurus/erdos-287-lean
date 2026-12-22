module
public import PowerRowCompatibility
@[expose] public section
namespace Erdos287
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem power43_certificate : ∀ ks ∈ choices [2,3,4],
    43 ∣ (ks.map (fun k : Nat => 12/k)).sum → 4 ∉ ks := by decide +kernel

theorem power569_certificate : ∀ ks ∈ choices [5,6,7,8,9,10,11,12,13,14,15,16],
    569 ∣ (ks.map (fun k : Nat => 720720/k)).sum → 13 ∈ ks → 12 ∉ ks := by
  have ok : (choices [5,6,7,8,9,10,11,12,13,14,15,16]).all
      (fun ks => !(decide (569 ∣ (ks.map (fun k : Nat => 720720/k)).sum) &&
          ks.contains 13 && ks.contains 12)) = true := by decide +kernel
  intro ks hm hd h13 h12
  have h := (List.all_eq_true.mp ok) ks hm
  simp [hd, h13, h12] at h

theorem power6829_certificate : ∀ ks ∈ choices [1],
    6829 ∣ (ks.map (fun k : Nat => 1/k)).sum → 1 ∉ ks := by decide +kernel

/-- The obstruction covers all endpoint pairs a ∈ [2277,6828], b ∈ [7397,9244]. -/
theorem rosa_power_three_rows_box (xs : List Nat)
    (hg : smallGaps xs) (hlo : ∀ d ∈ xs, 2277 ≤ d) (hhi : ∀ d ∈ xs, d ≤ 9244)
    (hl : ∃ d ∈ xs, d ≤ 6828) (hr : ∃ d ∈ xs, 7397 ≤ d)
    (he : numer xs = denom xs) : False := by
  have hp : ∀ d ∈ xs, 0 < d := fun d hd => by have := hlo d hd; omega
  have pp43 : ∀ r, r ∣ 43 → 1 < r → r < 43 → False := by
    intro r hd hr1 hr2
    have cert : ∀ r : Fin 43, 1 < r.val → ¬ r.val ∣ 43 := by decide +kernel
    exact cert ⟨r,hr2⟩ hr1 hd
  have pp569 : ∀ r, r ∣ 569 → 1 < r → r < 569 → False := by
    intro r hd hr1 hr2
    have cert : ∀ r : Fin 569, 1 < r.val → ¬ r.val ∣ 569 := by decide +kernel
    exact cert ⟨r,hr2⟩ hr1 hd
  have pp6829 : ∀ r, r ∣ 6829 → 1 < r → r < 6829 → False := by
    intro r hd hr1 hr2
    have cert : (List.range 6829).all (fun r => !(decide (1 < r) && decide (r ∣ 6829))) = true := by decide +kernel
    have hm : r ∈ List.range 6829 := List.mem_range.mpr hr2
    have hk := (List.all_eq_true.mp cert) r hm
    simp [hr1,hd] at hk
  have cover (p a K : Nat) (hpa : p*(a-1) < 2277) (hpk : 9244 < p*(a+K)) (hp' : 0 < p)
      (d : Nat) (hd : d ∈ xs) (dvd : p ∣ d) : d/p ∈ List.range' a K := by
    have h1 := hlo d hd
    have h2 := hhi d hd
    have h3 := Nat.div_mul_cancel dvd
    have low : a ≤ d/p := by
      apply Nat.le_of_not_gt
      intro h
      have hl : d/p ≤ a-1 := by omega
      have hmul := Nat.mul_le_mul_left p hl
      rw [Nat.mul_comm p (d/p), h3] at hmul
      omega
    have high : d/p < a+K := (Nat.div_lt_iff_lt_mul hp').2 (by simpa [Nat.mul_comm] using (Nat.lt_of_le_of_lt h2 hpk))
    exact List.mem_range'.mpr ⟨d/p-a,by omega,by omega⟩
  have r43 := confined_power_row_choices 43 1 12 2 3 xs (by decide) pp43 hg hp he
    (cover 1849 2 3 (by decide) (by decide) (by decide)) (by decide +kernel)
  have r569 := confined_row_choices 569 720720 5 12 xs (by decide) pp569 hg hp he
    (cover 569 5 12 (by decide) (by decide) (by decide)) (by decide +kernel)
  have r6829 := confined_row_choices 6829 1 1 1 xs (by decide) pp6829 hg hp he
    (cover 6829 1 1 (by decide) (by decide) (by decide)) (by decide +kernel)
  have h7396 : 7396 ∉ xs := by
    intro h
    apply power43_certificate _ r43.1 r43.2
    exact (confined_row_mem_iff xs 1849 4 (by decide)).2 h
  have h7397 : 7397 ∈ xs := by
    by_cases h : 7397 ∈ xs
    · exact h
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 7396 hg ⟨l,hlm,by omega⟩
        ⟨r,hrm,by have : r ≠ 7397 := fun e => h (e ▸ hrm); omega⟩ h7396 h
  have h6828 : 6828 ∉ xs := by
    intro h
    apply power569_certificate _ r569.1 r569.2
      ((confined_row_mem_iff xs 569 13 (by decide)).2 h7397)
    exact (confined_row_mem_iff xs 569 12 (by decide)).2 h
  have h6829 : 6829 ∉ xs := by
    intro h
    apply power6829_certificate _ r6829.1 r6829.2
    exact (confined_row_mem_iff xs 6829 1 (by decide)).2 h
  obtain ⟨l,hlm,hll⟩ := hl
  obtain ⟨r,hrm,hrr⟩ := hr
  exact no_internal_two_omissions xs 6828 hg
    ⟨l,hlm,by have : l ≠ 6828 := fun e => h6828 (e ▸ hlm); omega⟩
    ⟨r,hrm,by omega⟩ h6828 h6829
#print axioms rosa_power_three_rows_box
end Erdos287
