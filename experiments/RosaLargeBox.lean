module
public import RosaBox
@[expose] public section
namespace Erdos287

theorem large397_certificate : ∀ ks ∈ choices [2,3,4],
    397 ∣ (ks.map (fun k : Nat => 12/k)).sum → 3 ∉ ks := by decide +kernel

theorem large149_certificate : ∀ ks ∈ choices [4,5,6,7,8,9,10,11,12],
    149 ∣ (ks.map (fun k : Nat => 27720/k)).sum → 8 ∈ ks → 7 ∉ ks := by decide +kernel

theorem large521_certificate : ∀ ks ∈ choices [2,3],
    521 ∣ (ks.map (fun k : Nat => 6/k)).sum → 2 ∉ ks := by decide +kernel

/-- The obstruction covers all endpoint pairs a ∈ [557,1042], b ∈ [1192,1795]. -/
theorem rosa_large_three_rows_box (xs : List Nat)
    (hg : smallGaps xs) (hlo : ∀ d ∈ xs, 557 ≤ d) (hhi : ∀ d ∈ xs, d ≤ 1795)
    (hl : ∃ d ∈ xs, d ≤ 1042) (hr : ∃ d ∈ xs, 1192 ≤ d)
    (he : numer xs = denom xs) : False := by
  have hp : ∀ d ∈ xs, 0 < d := fun d hd => by have := hlo d hd; omega
  have pp397 : ∀ r, r ∣ 397 → 1 < r → r < 397 → False := by
    intro r hd hr1 hr2
    have cert : ∀ r : Fin 397, 1 < r.val → ¬ r.val ∣ 397 := by decide +kernel
    exact cert ⟨r,hr2⟩ hr1 hd
  have pp149 : ∀ r, r ∣ 149 → 1 < r → r < 149 → False := by
    intro r hd hr1 hr2
    have cert : ∀ r : Fin 149, 1 < r.val → ¬ r.val ∣ 149 := by decide +kernel
    exact cert ⟨r,hr2⟩ hr1 hd
  have pp521 : ∀ r, r ∣ 521 → 1 < r → r < 521 → False := by
    intro r hd hr1 hr2
    have cert : ∀ r : Fin 521, 1 < r.val → ¬ r.val ∣ 521 := by decide +kernel
    exact cert ⟨r,hr2⟩ hr1 hd
  have cover (p a K : Nat) (hpa : p*(a-1) < 557) (hpk : 1795 < p*(a+K)) (hp' : 0 < p)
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
  have r397 := confined_row_choices 397 12 2 3 xs (by decide) pp397 hg hp he
    (cover 397 2 3 (by decide) (by decide) (by decide)) (by decide +kernel)
  have r149 := confined_row_choices 149 27720 4 9 xs (by decide) pp149 hg hp he
    (cover 149 4 9 (by decide) (by decide) (by decide)) (by decide +kernel)
  have r521 := confined_row_choices 521 6 2 2 xs (by decide) pp521 hg hp he
    (cover 521 2 2 (by decide) (by decide) (by decide)) (by decide +kernel)
  have h1191 : 1191 ∉ xs := by
    intro h
    apply large397_certificate _ r397.1 r397.2
    exact (confined_row_mem_iff xs 397 3 (by decide)).2 h
  have h1192 : 1192 ∈ xs := by
    by_cases h : 1192 ∈ xs
    · exact h
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 1191 hg ⟨l,hlm,by omega⟩
        ⟨r,hrm,by have : r ≠ 1192 := fun e => h (e ▸ hrm); omega⟩ h1191 h
  have h1043 : 1043 ∉ xs := by
    intro h
    apply large149_certificate _ r149.1 r149.2
      ((confined_row_mem_iff xs 149 8 (by decide)).2 h1192)
    exact (confined_row_mem_iff xs 149 7 (by decide)).2 h
  have h1042 : 1042 ∉ xs := by
    intro h
    apply large521_certificate _ r521.1 r521.2
    exact (confined_row_mem_iff xs 521 2 (by decide)).2 h
  obtain ⟨l,hlm,hll⟩ := hl
  obtain ⟨r,hrm,hrr⟩ := hr
  exact no_internal_two_omissions xs 1042 hg
    ⟨l,hlm,by have : l ≠ 1042 := fun e => h1042 (e ▸ hlm); omega⟩
    ⟨r,hrm,by omega⟩ h1042 h1043
#print axioms rosa_large_three_rows_box
end Erdos287
