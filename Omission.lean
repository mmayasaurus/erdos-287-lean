module

public import Std
public import ResidueExperiment

@[expose] public section

namespace Erdos287

theorem coprime_mul {p u v : Nat} (hu : p.gcd u = 1) (hv : p.gcd v = 1) :
    p.gcd (u*v) = 1 := by
  have h := Nat.gcd_mul_right_dvd_mul_gcd p u v
  rw [hu,hv,Nat.one_mul] at h
  exact Nat.dvd_one.mp h

theorem gcd_one_of_prime_not_dvd (p d : Nat) (hp : 1 < p)
    (prime : ∀ r, r ∣ p → 1 < r → r < p → False) (hd : ¬p ∣ d) :
    p.gcd d = 1 := by
  have hle := Nat.le_of_dvd (by omega : 0 < p) (Nat.gcd_dvd_left p d)
  have hne : p.gcd d ≠ p := fun e => hd (e ▸ Nat.gcd_dvd_right p d)
  have hpos := Nat.gcd_pos_of_pos_left d (by omega : 0 < p)
  by_cases h : p.gcd d = 1
  · exact h
  · exact (prime _ (Nat.gcd_dvd_left p d) (by omega) (by omega)).elim

theorem bounded_power_clearing (p t d : Nat) (hp : 1 < p)
    (prime : ∀ r, r ∣ p → 1 < r → r < p → False)
    (hn : ¬p^(t+1) ∣ d) : ∃ u, p.gcd u = 1 ∧ d ∣ p^t*u := by
  induction t generalizing d with
  | zero =>
    have hnd : ¬p ∣ d := by simpa using hn
    exact ⟨d, gcd_one_of_prime_not_dvd p d hp prime hnd, by simp⟩
  | succ t ih =>
    by_cases hd : p ∣ d
    · obtain ⟨e, rfl⟩ := hd
      have hne : ¬ p^(t+1) ∣ e := by
        rintro ⟨v, rfl⟩
        apply hn
        refine ⟨v, ?_⟩
        rw [Nat.pow_succ p (t+1)]
        ac_rfl
      obtain ⟨u, hu, v, hv⟩ := ih e hne
      refine ⟨u, hu, v, ?_⟩
      calc
        p^(t+1)*u = p*(p^t*u) := by rw [Nat.pow_succ]; ac_rfl
        _ = (p*e)*v := by rw [hv, Nat.mul_assoc]
    · exact ⟨d, gcd_one_of_prime_not_dvd p d hp prime hd, Nat.dvd_mul_left _ _⟩

theorem combine_low_denominators (p t : Nat) (xs : List Nat)
    (hp : 1 < p) (prime : ∀ r, r ∣ p → 1 < r → r < p → False)
    (hlow : ∀ d ∈ xs, ¬p^(t+1) ∣ d) :
    ∃ C, p.gcd C = 1 ∧ ∀ d ∈ xs, d ∣ p^t*C := by
  induction xs with
  | nil => exact ⟨1, by simp⟩
  | cons d xs ih =>
    obtain ⟨C, hC, hxs⟩ := ih (fun u hu => hlow u (List.mem_cons_of_mem _ hu))
    obtain ⟨v, hv, hd⟩ := bounded_power_clearing p t d hp prime (hlow d (by simp))
    refine ⟨C*v, coprime_mul hC hv, ?_⟩
    intro u hu
    rcases List.mem_cons.mp hu with rfl | ht
    · exact Nat.dvd_trans hd (by rw [show p^t*(C*v) = (p^t*v)*C by ac_rfl]; exact Nat.dvd_mul_right _ _)
    · exact Nat.dvd_trans (hxs u ht) (by rw [← Nat.mul_assoc]; exact Nat.dvd_mul_right _ _)

#print axioms combine_low_denominators
end Erdos287

namespace Erdos287

/-- The low denominator divides L/p, so its cleared weight is zero modulo p. -/
theorem low_quotient_dvd (p L d : Nat) (hd : 0 < d)
    (h : ∃ K, L = p*K ∧ d ∣ K) : p ∣ L/d := by
  obtain ⟨K, he, v, hv⟩ := h
  refine ⟨v, ?_⟩
  rw [he,hv,show p*(d*v) = d*(p*v) by ac_rfl, Nat.mul_div_cancel_left _ hd]

theorem high_quotient_eq (A H C c : Nat) (hc : 0 < c) (hh : 0 < H)
    (hd : c ∣ A) : (A*H*C)/(c*H) = (A/c)*C := by
  obtain ⟨k,rfl⟩ := hd
  rw [Nat.mul_div_cancel_left _ hc, show c*k*H*C = (c*H)*(k*C) by ac_rfl,
    Nat.mul_div_cancel_left _ (Nat.mul_pos hc hh)]

/-- Collect just the high coefficients: weights not on the top layer
    contribute zero modulo p. -/
theorem high_coefficients_dvd (p L C : Nat) (xs : List Nat) (b : Nat → Nat)
    (hg : p.gcd C = 1)
    (hw : ∀ d ∈ xs, ∃ z, L/d = C*(b d) + p*z)
    (hs : p ∣ (xs.map (fun d => L/d)).sum) :
    p ∣ (xs.map b).sum := by
  have aux : ∃ z, (xs.map (fun d => L/d)).sum = C*(xs.map b).sum + p*z := by
    clear hs
    induction xs with
    | nil => exact ⟨0, by simp⟩
    | cons d xs ih =>
      obtain ⟨z,hz⟩ := hw d (by simp)
      obtain ⟨v,hv⟩ := ih (fun u hu => hw u (List.mem_cons_of_mem _ hu))
      refine ⟨z+v, ?_⟩
      simp only [List.map_cons,List.sum_cons,hz,hv,Nat.mul_add]
      ac_rfl
  obtain ⟨z,hz⟩ := aux
  rw [hz] at hs
  have hC := (Nat.dvd_add_iff_left (Nat.dvd_mul_right p z)).2 hs
  have hh := Nat.dvd_gcd_mul_iff_dvd_mul.2 hC
  simpa [hg] using hh

#print axioms high_coefficients_dvd
end Erdos287

namespace Erdos287

theorem sum_weight_filter (xs : List Nat) (test : Nat → Bool) (w : Nat → Nat) :
    (xs.map (fun d => if test d then w d else 0)).sum =
      ((xs.filter test).map w).sum := by
  induction xs with
  | nil => rfl
  | cons d xs ih => cases h : test d <;> simp [h,ih]

/-- Omits the entire top layer when its positive coefficient budget is less than p. -/
theorem top_layer_absent (p t A : Nat) (xs : List Nat)
    (hp : 1 < p) (prime : ∀ r, r ∣ p → 1 < r → r < p → False)
    (hpos : ∀ d ∈ xs, 0 < d) (he : numer xs = denom xs)
    (hd : ∀ d ∈ xs, p^(t+1) ∣ d → d / p^(t+1) ∣ A)
    (hwpos : ∀ d ∈ xs, p^(t+1) ∣ d → 0 < A / (d / p^(t+1)))
    (hbound : (((xs.filter (fun d => decide (p^(t+1) ∣ d))).map
      (fun d => A / (d / p^(t+1)))).sum) < p) :
    ∀ d ∈ xs, ¬p^(t+1) ∣ d := by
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
  have hzero : (xs.map b).sum = 0 := by
    have hf := sum_weight_filter xs (fun d => decide (H ∣ d)) (fun d => A/(d/H))
    have hlt : (xs.map b).sum < p := by
      have ht : ((xs.filter (fun d => decide (H ∣ d))).map (fun d => A/(d/H))).sum < p := hbound
      rw [← hf] at ht
      simpa only [decide_eq_true_eq,b] using ht
    by_cases hz : (xs.map b).sum = 0
    · exact hz
    · exact (Nat.not_lt_of_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hz) hdiv) hlt).elim
  intro d hm hH
  have hmem : b d ∈ xs.map b := List.mem_map.mpr ⟨d,hm,rfl⟩
  have hp' : 0 < b d := by
    change 0 < (if H ∣ d then A/(d/H) else 0)
    rw [if_pos hH]
    exact hwpos d hm hH
  have aux : ∀ ys : List Nat, b d ∈ ys → b d ≤ ys.sum := by
    intro ys hy
    induction ys with
    | nil => simp at hy
    | cons a ys ih =>
      rcases List.mem_cons.mp hy with e | h
      · simp [List.sum_cons,e]
      · simp only [List.sum_cons]; have := ih h; omega
  have := aux _ hmem
  omega

#print axioms top_layer_absent
end Erdos287
