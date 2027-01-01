import CompactPengAsymptoticDebt
open Filter
open scoped BigOperators
namespace Erdos287.CompactPole
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- Conditional uniform transfer from a positive weighted occupation
moment to a large number of distinct denominator primes. The actual
sieve weight lower bound, moment bound and contact construction are
explicit hypotheses; no analytic estimates are asserted here. -/
theorem eventually_peng_combined_debt {F J I : Type*}
    [DecidableEq F] [DecidableEq J] [DecidableEq I]
    (Fset : Finset F) (hF : 0 < Fset.card)
    (D d t : ℕ) (ht : 0 < t) (c : ℝ) (hc : 0 < c) :
    ∀ᶠ m : ℝ in atTop,
    ∀ (M a L : ℕ), (M : ℝ) = m → 0 < L →
    ∀ (S : Finset ℕ) (C : Finset I) (T : F → I → ℕ)
      (A : I → Finset J) (coeff : I → J → ℝ)
      (y : I → ℝ) (p q x : I → ℕ) (lp lq : I → F),
      (∀ f ∈ Fset, Set.InjOn (T f) C) →
      (∀ i ∈ C, ∀ f ∈ Fset, 0 < T f i ∧ T f i ≤ D*M) →
      (∀ i ∈ C, (A i).card ≤ ∏ f ∈ Fset, (T f i).divisors.card) →
      (∀ i ∈ C, ∀ j ∈ A i, |coeff i j| ≤ 1) →
      (∀ i ∈ C, y i ≤ 26) →
      c*m/(Real.log m)^d ≤ (∑ i ∈ C, (∑ j ∈ A i, coeff i j)^2) →
      (26/3.7133:ℝ)*(∑ i ∈ C, (∑ j ∈ A i, coeff i j)^2) ≤
        ∑ i ∈ C, (∑ j ∈ A i, coeff i j)^2*y i →
      (∀ i ∈ C, 7 < y i → lp i ∈ Fset ∧ lq i ∈ Fset ∧
        p i = T (lp i) i ∧ q i = T (lq i) i) →
      (∀ d ∈ S, 0 < d ∧ d ≤ M) → compactGapSafe S a M →
      (∀ i ∈ C, 7 < y i → (p i).Prime ∧ (q i).Prime ∧
        L ≤ p i ∧ L ≤ q i ∧ poleBudget (M/p i) < p i ∧
        poleBudget (M/q i) < q i ∧ a ≤ x i ∧ x i < M ∧
        p i ∣ x i ∧ q i ∣ x i+1) →
      ∃ E : Finset ℕ, (∀ v ∈ E, v.Prime ∧ L ≤ v ∧ v ∣ (gridMass S).den) ∧
        m^(1-2/(t:ℝ)) ≤ (E.card:ℝ) ∧ L^E.card ≤ (gridMass S).den := by
  classical
  let B : ℕ := divisorEnvelopeConstant (2*Fset.card*(2*t))*D
  have ht₂ : 0 < 2*t := by positivity
  have hpos : 0 < (9/100000:ℝ)*c := by positivity
  filter_upwards [eventually_weight_root_bound (B:ℝ) (by positivity) (2*t) ht₂,
    eventually_polylog_contact_debt ((9/100000:ℝ)*c) 1 hpos zero_lt_one d t Fset.card ht hF] with m hroot hdebt
  intro M a L hm hL S C T A coeff y p q x lp lq hinj hT hA hc' hy hmass hmoment hsel hS hg hcontact
  let w : I → ℝ := fun i => (∑ j ∈ A i, coeff i j)^2
  let G := C.filter (fun i => 7 < y i)
  have hgood : (9/100000:ℝ)*(∑ i ∈ C,w i) ≤ ∑ i ∈ G,w i :=
    peng26_weight_fraction C w y (fun i hi => sq_nonneg _) hy hmoment
  have hmass' : ((9/100000:ℝ)*c)*m/(Real.log m)^d ≤ ∑ i ∈ G,w i := by
    calc
      _ = (9/100000:ℝ)*(c*m/(Real.log m)^d) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hmass (by norm_num)).trans hgood
  have hw : ∀ i ∈ G, w i ≤ m^(1/(t:ℝ)) := by
    intro i hi
    have hiC := (Finset.mem_filter.mp hi).1
    let n := ∏ f ∈ Fset, (T f i).divisors.card
    have hwn : w i ≤ (n:ℝ)^2 := (sieve_weight_envelope (A i) (coeff i) (hc' i hiC)).trans
      (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hA i hiC) _)
    have hn := sieve_divisor_subpower Fset (fun f => T f i) (D*M) (2*t) ht₂ hF (hT i hiC)
    have hn' : ((n:ℝ)^2)^(2*t) ≤ (B:ℝ)*m := by
      rw [←hm]
      exact_mod_cast (show (n^2)^(2*t) ≤ B*M by simpa [B,n,mul_assoc] using hn)
    have hp := hroot (w i) (sq_nonneg _) ((pow_le_pow_left₀ (sq_nonneg _) hwn _).trans hn')
    have he : (2:ℝ)/((2*t:ℕ):ℝ)=1/(t:ℝ) := by
      push_cast
      have : (t:ℝ) ≠ 0 := by exact_mod_cast ht.ne'
      field_simp
    rw [he] at hp
    exact hp
  have hp : ∀ v : ℕ, (G.filter (fun i => p i=v)).card ≤ Fset.card := by
    intro v
    have h := selected_form_fiber_bound G Fset T lp
      (fun i hi => (hsel i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2).1)
      (fun f hf i hi j hj e => hinj f hf (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hj).1 e) v
    apply le_trans (Finset.card_le_card (t := G.filter (fun i => T (lp i) i=v)) ?_) h
    intro i hi
    obtain ⟨hiG,he⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨hiG, (hsel i (Finset.mem_filter.mp hiG).1 (Finset.mem_filter.mp hiG).2).2.2.1.symm.trans he⟩
  have hq : ∀ v : ℕ, (G.filter (fun i => q i=v)).card ≤ Fset.card := by
    intro v
    have h := selected_form_fiber_bound G Fset T lq
      (fun i hi => (hsel i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2).2.1)
      (fun f hf i hi j hj e => hinj f hf (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hj).1 e) v
    apply le_trans (Finset.card_le_card (t := G.filter (fun i => T (lq i) i=v)) ?_) h
    intro i hi
    obtain ⟨hiG,he⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨hiG, (hsel i (Finset.mem_filter.mp hiG).1 (Finset.mem_filter.mp hiG).2).2.2.2.symm.trans he⟩
  obtain ⟨E,hE,hW,hden⟩ := weighted_incidence_debt S a M G p q x Fset.card L w
    (m^(1/(t:ℝ))) hL (Real.rpow_nonneg (by rw [←hm]; positivity) _) hw hS hg
    (fun i hi => hcontact i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2) hp hq
  refine ⟨E,hE,hdebt E.card (by positivity) ?_,hden⟩
  have h := hmass'.trans hW
  push_cast at h
  simpa using h

#print axioms eventually_peng_combined_debt
end Erdos287.CompactPole
