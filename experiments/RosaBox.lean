module
public import CofactorCoverage
public import CoverLCM
@[expose] public section
namespace Erdos287
/-- Rosa's three-row obstruction stretched to a rectangular family of intervals.
    The arithmetic certificates use exact cleared reciprocal weights. -/
theorem rosa283_certificate : ∀ ks ∈ choices [1,2],
    283 ∣ (ks.map (fun k : Nat => 2/k)).sum → 1 ∉ ks := by decide +kernel

theorem rosa71_certificate : ∀ ks ∈ choices [4,5,6,7,8,9,10,11],
    71 ∣ (ks.map (fun k : Nat => 27720/k)).sum → 4 ∈ ks → 6 ∉ ks := by decide +kernel

theorem rosa61_certificate : ∀ ks ∈ choices [5,6,7,8,9,10,11,12],
    61 ∣ (ks.map (fun k : Nat => 27720/k)).sum → 7 ∉ ks := by decide +kernel

-- The range-restricted version of the project's general cofactor theorem.
theorem confined_row_choices (p A a K : Nat) (xs : List Nat)
    (hp : 1 < p) (prime : ∀ r, r ∣ p → 1 < r → r < p → False)
    (hg : smallGaps xs) (hpos : ∀ d ∈ xs, 0 < d) (he : numer xs = denom xs)
    (hcover : ∀ d ∈ xs, p ∣ d → d / p ∈ List.range' a K)
    (hweights : ∀ k ∈ List.range' a K, k ∣ A) :
    let ks := (xs.filter (fun d => decide (p ∣ d))).map (fun d => d/p)
    ks ∈ choices (List.range' a K) ∧ p ∣ (ks.map (fun k => A/k)).sum := by
  let ks := (xs.filter (fun d => decide (p ∣ d))).map (fun d => d/p)
  have hpair : ks.Pairwise (· < ·) := by
    apply List.pairwise_map.mpr
    have hf := List.Pairwise.filter (fun d => decide (p ∣ d)) (smallGaps_ordered _ hg)
    apply hf.imp_of_mem
    intro u v hu hv huv
    have hud : p ∣ u := of_decide_eq_true (List.mem_filter.mp hu).2
    have hvd : p ∣ v := of_decide_eq_true (List.mem_filter.mp hv).2
    apply Nat.lt_of_not_ge
    intro h
    have hh := Nat.mul_le_mul_right p h
    rw [Nat.div_mul_cancel hvd, Nat.div_mul_cancel hud] at hh
    omega
  constructor
  · apply mem_choices_of_sublist
    apply sorted_subset_sublist hpair
    · simpa using List.pairwise_lt_range' (s := a) (n := K)
    · intro k hk
      obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hk
      obtain ⟨hm,hv⟩ := List.mem_filter.mp hd
      exact hcover d hm (of_decide_eq_true hv)
  · simpa only [Nat.pow_one, Nat.zero_add, List.map_map, Function.comp_def, ks] using
      top_layer_congruence p 0 A xs hp prime hpos he
        (by intro d hd hdiv; have dv : p ∣ d := by simpa using hdiv
            have h := hweights _ (hcover d hd dv)
            simpa using h)

theorem confined_row_mem_iff (xs : List Nat) (p c : Nat) (hp : 0 < p) :
    c ∈ ((xs.filter (fun d => decide (p ∣ d))).map (fun d => d/p)) ↔ p*c ∈ xs := by
  constructor
  · intro h
    obtain ⟨d,hd,hc⟩ := List.mem_map.mp h
    obtain ⟨hm,hv⟩ := List.mem_filter.mp hd
    have hdiv := of_decide_eq_true hv
    have e := Nat.div_mul_cancel hdiv
    rw [hc] at e
    rw [Nat.mul_comm] at e
    rw [e]
    exact hm
  · intro hm
    apply List.mem_map.mpr
    exact ⟨p*c, List.mem_filter.mpr ⟨hm, by exact decide_eq_true (Nat.dvd_mul_right p c)⟩, Nat.mul_div_cancel_left c hp⟩

/-- For any increasing gap-valid list contained in [245,792] that
brackets the two adjacency sites, equality to 1 is impossible. -/
theorem rosa_three_rows_box (xs : List Nat)
    (hg : smallGaps xs) (hlo : ∀ d ∈ xs, 245 ≤ d) (hhi : ∀ d ∈ xs, d ≤ 792)
    (hl : ∃ d ∈ xs, d ≤ 283) (hr : ∃ d ∈ xs, 427 ≤ d)
    (he : numer xs = denom xs) : False := by
  have hp : ∀ d ∈ xs, 0 < d := fun d hd => by have := hlo d hd; omega
  have pp283 : ∀ r, r ∣ 283 → 1 < r → r < 283 → False := by
    intro r hd hr1 hr2
    have cert : ∀ r : Fin 283, 1 < r.val → ¬ r.val ∣ 283 := by decide +kernel
    exact cert ⟨r,hr2⟩ hr1 hd
  have pp71 : ∀ r, r ∣ 71 → 1 < r → r < 71 → False := by
    intro r hd hr1 hr2
    have cert : ∀ r : Fin 71, 1 < r.val → ¬ r.val ∣ 71 := by decide +kernel
    exact cert ⟨r,hr2⟩ hr1 hd
  have pp61 : ∀ r, r ∣ 61 → 1 < r → r < 61 → False := by
    intro r hd hr1 hr2
    have cert : ∀ r : Fin 61, 1 < r.val → ¬ r.val ∣ 61 := by decide +kernel
    exact cert ⟨r,hr2⟩ hr1 hd
  have cover (p a K : Nat) (hpa : p*(a-1) < 245) (hpk : 792 < p*(a+K)) (hp' : 0 < p)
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
  have r283 := confined_row_choices 283 2 1 2 xs (by decide) pp283 hg hp he
    (cover 283 1 2 (by decide) (by decide) (by decide)) (by decide +kernel)
  have r71 := confined_row_choices 71 27720 4 8 xs (by decide) pp71 hg hp he
    (cover 71 4 8 (by decide) (by decide) (by decide)) (by decide +kernel)
  have r61 := confined_row_choices 61 27720 5 8 xs (by decide) pp61 hg hp he
    (cover 61 5 8 (by decide) (by decide) (by decide)) (by decide +kernel)
  have h283 : 283 ∉ xs := by
    intro h
    apply rosa283_certificate _ r283.1 r283.2
    apply (confined_row_mem_iff xs 283 1 (by decide)).2
    simpa using h
  have h284 : 284 ∈ xs := by
    by_cases h : 284 ∈ xs
    · exact h
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 283 hg ⟨l,hlm,by have : l ≠ 283 := fun e => h283 (e ▸ hlm); omega⟩
        ⟨r,hrm,by omega⟩ h283 h
  have h426 : 426 ∉ xs := by
    intro h
    apply rosa71_certificate _ r71.1 r71.2
      ((confined_row_mem_iff xs 71 4 (by decide)).2 h284)
    exact (confined_row_mem_iff xs 71 6 (by decide)).2 h
  have h427 : 427 ∉ xs := by
    intro h
    apply rosa61_certificate _ r61.1 r61.2
    exact (confined_row_mem_iff xs 61 7 (by decide)).2 h
  obtain ⟨l,hlm,hll⟩ := hl
  obtain ⟨r,hrm,hrr⟩ := hr
  exact no_internal_two_omissions xs 426 hg ⟨l,hlm,by omega⟩
    ⟨r,hrm,by have : r ≠ 427 := fun e => h427 (e ▸ hrm); omega⟩ h426 h427
#print axioms rosa_three_rows_box
end Erdos287
