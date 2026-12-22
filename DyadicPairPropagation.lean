module

public import DyadicPrimeDivisorWindow
public import CofactorCoverage

@[expose] public section

namespace Erdos287

/-- Through the next four multiples of a power of two, all even multiples
are excluded and the first and third multiples must be selected together.
This is a forced equality rather than an unconditional exclusion. -/
theorem dyadic_first_third_together (k U : Nat) (hk : 0 < k)
    (hfive : U < 5*2^k) (xs : List Nat) (hg : smallGaps xs)
    (hpos : ∀ d ∈ xs, 0 < d) (he : numer xs = denom xs)
    (hmax : ∀ d ∈ xs, d ≤ U) :
    (2^k ∈ xs ↔ 3*2^k ∈ xs) ∧ 2*2^k ∉ xs ∧ 4*2^k ∉ xs := by
  let P := 2^k
  change U < 5*P at hfive
  have hP : 0 < P := Nat.pow_pos (by decide)
  have hn := smallGaps_nodup _ hg
  have h4eq : 2^(k+1+1) = 4*P := by
    rw [Nat.pow_succ, Nat.pow_succ]
    change P*2*2 = 4*P
    omega
  have omit4 := absent_of_bounded_multiples 2 (k+1) 1 1 xs (by decide)
    (by intro r _ lo hi; omega) hn hpos he
    (by intro d hd; rw [h4eq]; have := hmax d hd; omega)
    (by decide) (by decide)
  have h4 : 4*P ∉ xs := fun h => omit4 _ h (by rw [h4eq]; exact Nat.dvd_refl _)
  have h2eq : 2^(k+1) = 2*P := by
    rw [Nat.pow_succ]
    exact Nat.mul_comm _ _
  have h2P : 0 < 2*P := by omega
  have cov2 : ∀ d ∈ xs, 2^(k+1) ∣ d → d/2^(k+1) ∈ [1] := by
    rw [h2eq]
    intro d hd hv
    have hposq : 0 < d/(2*P) := Nat.div_pos (Nat.le_of_dvd (hpos d hd) hv) h2P
    have hb : d/(2*P) < 3 := (Nat.div_lt_iff_lt_mul h2P).mpr
      (by have := hmax d hd; omega)
    have hne : d/(2*P) ≠ 2 := fun e => by
      have h := Nat.div_mul_cancel hv
      rw [e] at h
      have hd4 : d = 4*P := by omega
      exact h4 (hd4 ▸ hd)
    simp only [List.mem_singleton]
    omega
  have omit2 := absent_with_cofactor_cover 2 k 1 xs [1] (by decide)
    (by intro r _ lo hi; omega) hn hpos he cov2 (by decide) (by decide)
  have h2 : 2*P ∉ xs := fun h => omit2 _ h (by rw [h2eq]; exact Nat.dvd_refl _)
  let t := k-1
  have htk : t+1 = k := by dsimp [t]; omega
  have cov : ∀ d ∈ xs, P ∣ d → d/P ∈ [1,3] := by
    intro d hd hv
    have hposq : 0 < d/P := Nat.div_pos (Nat.le_of_dvd (hpos d hd) hv) hP
    have hb : d/P < 5 := (Nat.div_lt_iff_lt_mul hP).mpr
      (by have := hmax d hd; omega)
    have hne2 : d/P ≠ 2 := fun e => by
      have h := Nat.div_mul_cancel hv
      rw [e] at h
      exact h2 (h.symm ▸ hd)
    have hne4 : d/P ≠ 4 := fun e => by
      have h := Nat.div_mul_cancel hv
      rw [e] at h
      exact h4 (h.symm ▸ hd)
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  let ys := (xs.filter (fun d => decide (P ∣ d))).map (fun d => d/P)
  have hs : ys.Sublist [1,3] := by
    apply sorted_subset_sublist
    · have hf := List.Pairwise.filter (fun d => decide (P ∣ d)) (smallGaps_ordered _ hg)
      apply List.pairwise_map.mpr
      apply hf.imp_of_mem
      intro a b ha hb hab
      have hda : P ∣ a := of_decide_eq_true (List.mem_filter.mp ha).2
      have hdb : P ∣ b := of_decide_eq_true (List.mem_filter.mp hb).2
      apply Nat.lt_of_not_ge
      intro h
      have h' := Nat.mul_le_mul_right P h
      rw [Nat.div_mul_cancel hda, Nat.div_mul_cancel hdb] at h'
      omega
    · decide
    · intro a ha
      obtain ⟨d,hd,rfl⟩ := List.mem_map.mp ha
      have hh := List.mem_filter.mp hd
      exact cov d hh.1 (of_decide_eq_true hh.2)
  have hw : 2 ∣ (ys.map (fun c => 3/c)).sum := by
    have hh := top_layer_congruence 2 t 3 xs (by decide) (by intro r _ lo hi; omega) hpos he
      (by rw [htk]; intro d hd hv; have hh := cov d hd hv; simpa using
        (show ∀ c ∈ [1,3], c ∣ 3 from by decide) _ hh)
    rw [htk] at hh
    simpa only [ys, List.map_map, Function.comp_def, P] using hh
  have cert : ∀ cs ∈ choices [1,3], 2 ∣ (cs.map (fun c => 3/c)).sum →
      (1 ∈ cs ↔ 3 ∈ cs) := by decide
  have hmem (c : Nat) : c ∈ ys ↔ c*P ∈ xs := by
    constructor
    · intro hm
      obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hm
      obtain ⟨hh,hv⟩ := List.mem_filter.mp hd
      rw [Nat.div_mul_cancel (of_decide_eq_true hv)]
      exact hh
    · intro hm
      exact List.mem_map.mpr ⟨c*P, List.mem_filter.mpr ⟨hm,
        decide_eq_true (Nat.dvd_mul_left _ _)⟩, Nat.mul_div_cancel c hP⟩
  exact ⟨by simpa [P] using ((hmem 1).symm.trans
    ((cert ys (mem_choices_of_sublist hs) hw).trans (hmem 3))), h2, h4⟩

#print axioms dyadic_first_third_together
end Erdos287
