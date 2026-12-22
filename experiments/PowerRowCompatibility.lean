module
public import RosaBox
@[expose] public section
namespace Erdos287
theorem confined_power_row_choices (p t A a K : Nat) (xs : List Nat)
    (hp : 1 < p) (prime : ∀ r, r ∣ p → 1 < r → r < p → False)
    (hg : smallGaps xs) (hpos : ∀ d ∈ xs, 0 < d) (he : numer xs = denom xs)
    (hcover : ∀ d ∈ xs, p^(t+1) ∣ d → d / p^(t+1) ∈ List.range' a K)
    (hweights : ∀ k ∈ List.range' a K, k ∣ A) :
    let ks := (xs.filter (fun d => decide (p^(t+1) ∣ d))).map (fun d => d/p^(t+1))
    ks ∈ choices (List.range' a K) ∧ p ∣ (ks.map (fun k => A/k)).sum := by
  let ks := (xs.filter (fun d => decide (p^(t+1) ∣ d))).map (fun d => d/p^(t+1))
  have hpair : ks.Pairwise (· < ·) := by
    apply List.pairwise_map.mpr
    have hf := List.Pairwise.filter (fun d => decide (p^(t+1) ∣ d)) (smallGaps_ordered _ hg)
    apply hf.imp_of_mem
    intro u v hu hv huv
    have hud : p^(t+1) ∣ u := of_decide_eq_true (List.mem_filter.mp hu).2
    have hvd : p^(t+1) ∣ v := of_decide_eq_true (List.mem_filter.mp hv).2
    apply Nat.lt_of_not_ge
    intro h
    have hh := Nat.mul_le_mul_right (p^(t+1)) h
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
  · simpa only [List.map_map, Function.comp_def, ks] using
      top_layer_congruence p t A xs hp prime hpos he
        (by intro d hd hdiv; have dv : p^(t+1) ∣ d := hdiv
            have h := hweights _ (hcover d hd dv)
            simpa using h)


#print axioms confined_power_row_choices
end Erdos287
