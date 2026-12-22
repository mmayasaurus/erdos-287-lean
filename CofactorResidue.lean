module

public import Omission

@[expose] public section


namespace Erdos287

theorem top_layer_congruence (p t A : Nat) (xs : List Nat)
    (hp : 1 < p) (prime : ∀ r, r ∣ p → 1 < r → r < p → False)
    (hpos : ∀ d ∈ xs, 0 < d) (he : numer xs = denom xs)
    (hd : ∀ d ∈ xs, p^(t+1) ∣ d → d / p^(t+1) ∣ A)
    : p ∣ (((xs.filter (fun d => decide (p^(t+1) ∣ d))).map
      (fun d => A / (d / (p^(t+1))))).sum) := by
  let H := p^(t+1)
  let low := xs.filter (fun d => !decide (H ∣ d))
  obtain ⟨C, hC, hlow⟩ := combine_low_denominators p t low hp prime
    (by intro d hm; have h := (List.mem_filter.mp hm).2; simpa [H] using h)
  let L := A*H*C
  let b := fun d => if H ∣ d then A/(d/H) else 0
  have hL : L = p*(A*p^t*C) := by dsimp [L,H]; rw [Nat.pow_succ]; ac_rfl
  have data : ∀ d ∈ xs, d ∣ L ∧ ∃ z, L/d = C*b d + p*z := by
    intro d hm
    by_cases h : H ∣ d
    · have hH : 0 < H := Nat.pow_pos (by omega)
      have hc : 0 < d/H := Nat.div_pos (Nat.le_of_dvd (hpos d hm) h) hH
      have hct := hd d hm h
      have eqd := Nat.div_mul_cancel h
      have hx : (d/H)*H ∣ A*H := Nat.mul_dvd_mul_right hct H
      rw [eqd] at hx
      refine ⟨Nat.dvd_mul_right_of_dvd hx C, 0, ?_⟩
      have eq := high_quotient_eq A H C (d/H) hc hH hct
      rw [eqd] at eq
      simpa [L,b,h,Nat.mul_comm] using eq
    · have hlt : d ∈ low := List.mem_filter.mpr ⟨hm, by simp [h]⟩
      have hdK : d ∣ A*p^t*C := by
        rw [Nat.mul_assoc]
        exact Nat.dvd_mul_left_of_dvd (hlow d hlt) A
      have hdl : d ∣ L := by rw [hL]; exact Nat.dvd_mul_left_of_dvd hdK p
      obtain ⟨z,hz⟩ := low_quotient_dvd p L d (hpos d hm) ⟨_,hL,hdK⟩
      exact ⟨hdl,z,by simpa [b,h] using hz⟩
  have hsum := sum_div_eq_of_cleared L xs hpos (fun d hm => (data d hm).1) he
  have hdiv := high_coefficients_dvd p L C xs b hC (fun d hm => (data d hm).2)
    (by rw [hsum,hL]; exact Nat.dvd_mul_right _ _)
  rw [← sum_weight_filter xs (fun d => decide (H ∣ d)) (fun d => A/(d/H))]
  simpa only [decide_eq_true_eq, b, H] using hdiv

/-- Rule out one cofactor without requiring that every modular subset be empty. -/
theorem absent_of_cofactor_residue (p t A c : Nat) (xs cs : List Nat)
    (hp : 1 < p) (prime : ∀ r, r ∣ p → 1 < r → r < p → False)
    (hpos : ∀ d ∈ xs, 0 < d) (he : numer xs = denom xs)
    (cover : ∀ d ∈ xs, p^(t+1) ∣ d → d / p^(t+1) ∈ cs)
    (weights : ∀ k ∈ cs, k ∣ A)
    (cert : ∀ ks ∈ choices cs, p ∣ (ks.map (fun k => A/k)).sum → c ∉ ks)
    (hsub : (((xs.filter (fun d => decide (p^(t+1) ∣ d))).map
      (fun d => d / p^(t+1)))).Sublist cs) :
    p^(t+1)*c ∉ xs := by
  let H := p^(t+1)
  let ks := (xs.filter (fun d => decide (H ∣ d))).map (fun d => d/H)
  have hc : p ∣ (ks.map (fun k => A/k)).sum := by
    simpa only [ks, List.map_map, Function.comp_def, H] using
      top_layer_congruence p t A xs hp prime hpos he
        (fun d hd dv => weights _ (cover d hd dv))
  have hnc := cert ks (mem_choices_of_sublist hsub) hc
  intro hm
  apply hnc
  have hv : H ∣ H*c := Nat.dvd_mul_right _ _
  exact List.mem_map.mpr ⟨H*c, List.mem_filter.mpr ⟨hm, decide_eq_true hv⟩,
    Nat.mul_div_cancel_left c (Nat.pow_pos (by omega))⟩

/-- An example in which a nonempty zero residue subset exists, but the
    second cofactor is still impossible. -/
theorem nineteen_second_cofactor_absent :
    ∀ ks ∈ choices [1,2,3,4], 19 ∣ (ks.map (fun k : Nat => 12/k)).sum → 2 ∉ ks := by
  decide +kernel

theorem nineteen_nonempty_zero_residue :
    [1,3,4] ∈ choices [1,2,3,4] ∧ 19 ∣ ([1,3,4].map (fun k : Nat => 12/k)).sum := by
  decide +kernel

#print axioms absent_of_cofactor_residue
end Erdos287
