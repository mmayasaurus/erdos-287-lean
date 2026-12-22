module

public import CoverLCM

@[expose] public section

namespace Erdos287

/-- Only still-possible cofactors need to appear in the modular budget.
This allows previously excluded denominators to strengthen a later exclusion. -/
theorem absent_with_cofactor_cover (p t A : Nat) (xs cs : List Nat)
    (hp : 1 < p) (prime : ∀ r, r ∣ p → 1 < r → r < p → False)
    (hn : xs.Nodup) (hpos : ∀ d ∈ xs, 0 < d) (he : numer xs = denom xs)
    (cover : ∀ d ∈ xs, p^(t+1) ∣ d → d / p^(t+1) ∈ cs)
    (hc : ∀ c ∈ cs, c ∣ A ∧ 0 < A/c)
    (hs : (cs.map (fun c => A/c)).sum < p) :
    ∀ d ∈ xs, ¬p^(t+1) ∣ d := by
  let H := p^(t+1)
  have hH : 0 < H := Nat.pow_pos (by omega)
  apply top_layer_absent p t A xs hp prime hpos he
  · intro d hd hdiv
    exact (hc _ (cover d hd hdiv)).1
  · intro d hd hdiv
    exact (hc _ (cover d hd hdiv)).2
  · let f := fun d : Nat => decide (H ∣ d)
    let w := fun d : Nat => A/(d/H)
    have hd := weighted_domination w (xs.filter f) (cs.map (fun c => H*c))
      (List.Pairwise.filter f hn) (by
        intro d hm
        obtain ⟨hm, hv⟩ := List.mem_filter.mp hm
        have hv' : H ∣ d := of_decide_eq_true hv
        exact List.mem_map.mpr ⟨d/H, cover d hm hv', Nat.mul_comm _ _ ▸ Nat.div_mul_cancel hv'⟩)
    rw [List.map_map] at hd
    have hw : (w ∘ (fun c => H*c)) = (fun c => A/c) := by
      funext c
      change A/(H*c/H) = A/c
      rw [Nat.mul_div_cancel_left c hH]
    rw [hw] at hd
    exact Nat.lt_of_le_of_lt hd hs

#print axioms absent_with_cofactor_cover
end Erdos287
