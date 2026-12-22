module

public import Omission
public import Harmonic

@[expose] public section


namespace Erdos287

theorem absent_of_bounded_multiples (p t A K : Nat) (xs : List Nat)
    (hp : 1 < p) (prime : ∀ r, r ∣ p → 1 < r → r < p → False)
    (hn : xs.Nodup) (hpos : ∀ d ∈ xs, 0 < d) (he : numer xs = denom xs)
    (hmax : ∀ d ∈ xs, d < (K+1)*p^(t+1))
    (hc : ∀ c ∈ List.range' 1 K, c ∣ A ∧ 0 < A/c)
    (hs : ((List.range' 1 K).map (fun c => A/c)).sum < p) :
    ∀ d ∈ xs, ¬p^(t+1) ∣ d := by
  let H := p^(t+1)
  have hH : 0 < H := Nat.pow_pos (by omega)
  let cs := List.range' 1 K
  have help : ∀ d ∈ xs, H ∣ d → ∃ c ∈ cs, d = H*c ∧ d/H = c := by
    intro d hm hdiv
    obtain ⟨c, rfl⟩ := hdiv
    have hc0 : 0 < c := by
      apply Nat.pos_of_ne_zero
      intro h
      have z : c = 0 := h
      have hh := hpos (H*c) hm
      simp [z] at hh
    have hc1 : c < K+1 := by
      have hh := hmax (H*c) hm
      change H*c < (K+1)*H at hh
      rw [Nat.mul_comm (K+1) H] at hh
      exact Nat.lt_of_mul_lt_mul_left hh
    refine ⟨c, List.mem_range'.mpr ⟨c-1, by omega, by simp; omega⟩, rfl, ?_⟩
    exact Nat.mul_div_cancel_left c hH
  apply top_layer_absent p t A xs hp prime hpos he
  · intro d hm hv
    obtain ⟨c, hm', _, eq⟩ := help d hm hv
    rw [eq]
    exact (hc c hm').1
  · intro d hm hv
    obtain ⟨c, hm', _, eq⟩ := help d hm hv
    rw [eq]
    exact (hc c hm').2
  · let f := fun d : Nat => decide (H ∣ d)
    let w := fun d : Nat => A/(d/H)
    have hd := weighted_domination w (xs.filter f) (cs.map (fun c => H*c))
      (List.Pairwise.filter f hn) (by
        intro d hm
        obtain ⟨hm, hv⟩ := List.mem_filter.mp hm
        obtain ⟨c, hm', eq, _⟩ := help d hm (of_decide_eq_true hv)
        exact List.mem_map.mpr ⟨c, hm', eq.symm⟩)
    rw [List.map_map] at hd
    have hw : (w ∘ (fun c => H*c)) = (fun c => A/c) := by
      funext c
      change A/(H*c/H) = A/c
      rw [Nat.mul_div_cancel_left c hH]
    rw [hw] at hd
    exact Nat.lt_of_le_of_lt hd hs


theorem smallGaps_ordered (xs : List Nat) (hg : smallGaps xs) :
    xs.Pairwise (· < ·) := by
  induction xs with
  | nil => simp
  | cons a tail ih =>
    cases tail with
    | nil => simp
    | cons b ys =>
      obtain ⟨hab, _, ht⟩ := hg
      have hb := ih ht
      exact List.pairwise_cons.mpr ⟨fun c hc => by
        rcases List.mem_cons.mp hc with rfl | hc
        · exact hab
        · exact Nat.lt_trans hab ((List.pairwise_cons.mp hb).1 c hc), hb⟩

theorem smallGaps_nodup (xs : List Nat) (hg : smallGaps xs) : xs.Nodup :=
  (smallGaps_ordered xs hg).imp (fun hab => Nat.ne_of_lt hab)

private theorem coefficient60 : ∀ c ∈ List.range' 1 5, c ∣ 60 ∧ 0 < 60/c := by
  simp [List.range']

private theorem coefficient2 : ∀ c ∈ List.range' 1 2, c ∣ 2 ∧ 0 < 2/c := by
  simp [List.range']

theorem certified_window_power (q h p U t : Nat)
    (hhdef : h = q^(t+1)) (hpdef : p = 2*h+1)
    (hq137 : 137 < q) (hp3 : 3 < p)
    (primeQ : ∀ r, r ∣ q → 1 < r → r < q → False)
    (primeP : ∀ r, r ∣ p → 1 < r → r < p → False)
    (huQ : U < 6*h) (huP : U < 3*p) (hb : 0 < (p-1)/64) (huB : U ≤ 173*((p-1)/64))
    (xs : List Nat) (M : Nat) (hc : Counterexample xs)
    (hm : M ∈ xs) (hu : ∀ d ∈ xs, d ≤ M)
    (hlo : p ≤ M) (hhi : M ≤ U) : False := by
  have hq1 : 1 < q := by omega
  have hp1 : 1 < p := by omega
  obtain ⟨_, hpos', hg, he⟩ := hc
  have hn := smallGaps_nodup xs hg
  have hpos : ∀ d ∈ xs, 0 < d := fun d hd => Nat.lt_trans (by decide) (hpos' d hd)
  have hmax : ∀ d ∈ xs, d ≤ U := fun d hd => Nat.le_trans (hu d hd) hhi
  have hq := absent_of_bounded_multiples q t 60 5 xs hq1 primeQ
    hn hpos he (by rw [← hhdef]; exact fun d hd => Nat.lt_of_le_of_lt (hmax d hd) huQ)
    coefficient60 (by change 137 < q; exact hq137)
  have hp := absent_of_bounded_multiples p 0 2 2 xs hp1 primeP
    hn hpos he (by simpa using fun d hd => Nat.lt_of_le_of_lt (hmax d hd) huP)
    coefficient2 (by change 3 < p; exact hp3)
  have hN : p-1 = 2*h := by rw [hpdef, Nat.add_sub_cancel]
  have hx0 : 2*h ∉ xs := fun hd => hq _ hd (by rw [← hhdef]; exact ⟨2, Nat.mul_comm _ _⟩)
  have hx1 : 2*h+1 ∉ xs := fun hd => hp _ hd (by simpa only [Nat.zero_add, Nat.pow_one, ← hpdef] using Nat.dvd_refl p)
  obtain ⟨d, hd, hle⟩ := harmonic_low_member (p-1) U xs hn
    hb huB hmax hpos he
  rw [hN] at hle
  have hdlt : d < 2*h := Nat.lt_of_le_of_ne hle (fun e => hx0 (e ▸ hd))
  have hmgt : 2*h+1 < M := Nat.lt_of_le_of_ne (hpdef ▸ hlo) (fun e => hx1 (e.symm ▸ hm))
  exact no_internal_two_omissions xs (2*h) hg ⟨d, hd, hdlt⟩ ⟨M, hm, hmgt⟩ hx0 hx1

theorem certified_window (q h p U : Nat)
    (hhdef : h = q^127) (hpdef : p = 2*h+1)
    (hq137 : 137 < q) (hp3 : 3 < p)
    (primeQ : ∀ r, r ∣ q → 1 < r → r < q → False)
    (primeP : ∀ r, r ∣ p → 1 < r → r < p → False)
    (huQ : U < 6*h) (huP : U < 3*p) (hb : 0 < (p-1)/64) (huB : U ≤ 173*((p-1)/64))
    (xs : List Nat) (M : Nat) (hc : Counterexample xs)
    (hm : M ∈ xs) (hu : ∀ d ∈ xs, d ≤ M)
    (hlo : p ≤ M) (hhi : M ≤ U) : False :=
  certified_window_power q h p U 126 hhdef hpdef hq137 hp3 primeQ primeP
    huQ huP hb huB xs M hc hm hu hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem first_exclusion_window (xs : List Nat) (M : Nat) (hc : Counterexample xs)
    (hm : M ∈ xs) (hu : ∀ d ∈ xs, d ≤ M)
    (hlo : p ≤ M) (hhi : M ≤ lowerEnd) : False :=
  certified_window q h p lowerEnd rfl rfl (by decide) (by decide +kernel)
    q_no_proper_divisor p_no_proper_divisor frontier_overlap.2.2.2 frontier_overlap.2.2.1
    block_partition_checks.1 block_partition_checks.2.2.1 xs M hc hm hu hlo hhi

#print axioms first_exclusion_window

def unitSum (xs : List Nat) : Rat :=
  (xs.map (fun a : Nat => (1 : Rat) / (a : Rat))).sum

theorem unitSum_divInt (xs : List Nat) (hpos : ∀ d ∈ xs, 0 < d) :
    unitSum xs = Rat.divInt (numer xs : Int) (denom xs : Int) := by
  induction xs with
  | nil => decide
  | cons a tail ih =>
    have ha : a ≠ 0 := Nat.ne_of_gt (hpos a (by simp))
    have ht : ∀ b ∈ tail, 0 < b := fun b hb => hpos b (List.mem_cons_of_mem _ hb)
    have hd : denom tail ≠ 0 := Nat.ne_of_gt (denom_pos tail ht)
    have hf : (1 : Rat) / (a : Rat) = Rat.divInt 1 (a : Int) := by
      rw [Rat.div_def, Rat.one_mul, Rat.inv_def]
      rfl
    change (1 : Rat) / (a : Rat) + unitSum tail =
      Rat.divInt (numer (a :: tail) : Int) (denom (a :: tail) : Int)
    rw [hf, ih ht, Rat.divInt_add_divInt _ _ (Int.ofNat_ne_zero.mpr ha) (Int.ofNat_ne_zero.mpr hd)]
    simp [numer, denom]
    rw [Int.mul_comm (↑(numer tail)) (↑a)]

theorem unitSum_one_iff (xs : List Nat) (hpos : ∀ d ∈ xs, 0 < d) :
    unitSum xs = 1 ↔ numer xs = denom xs := by
  have hd := Int.ofNat_ne_zero.mpr (Nat.ne_of_gt (denom_pos xs hpos))
  rw [unitSum_divInt xs hpos]
  change Rat.divInt _ _ = Rat.divInt 1 1 ↔ _
  rw [Rat.divInt_eq_divInt_iff hd (by decide)]
  simp [Int.ofNat_inj]

theorem no_unit_sum_in_first_window (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hlo : p ≤ M) (hhi : M ≤ lowerEnd)
    (hlen : 2 ≤ xs.length) (hpos : ∀ d ∈ xs, 1 < d)
    (he : unitSum xs = 1) : ¬smallGaps xs := by
  intro hg
  obtain ⟨hm', hu⟩ := List.max?_eq_some_iff.mp hm
  exact first_exclusion_window xs M
    ⟨hlen, hpos, hg, (unitSum_one_iff xs (fun d hd => Nat.lt_trans (by decide) (hpos d hd))).mp he⟩
    hm' hu hlo hhi

#print axioms no_unit_sum_in_first_window
end Erdos287
