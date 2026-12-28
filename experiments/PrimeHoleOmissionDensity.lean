import PrimeHoleFourierRate
import PrimeHoleMissingZero
import PrimeHoleZeroFreeScalar
open scoped BigOperators Topology
open Filter
namespace Erdos287
set_option maxHeartbeats 1000000
/-- A quantitative transfer from a Fourier missing-target bound
to vanishing omitted-column density. All scale parameters are
explicit; the analytic bound is supplied as a separate lemma. -/
theorem eventual_prime_hole_omission_density (D:ℕ) (hD:0<D):
    ∀ᶠ n:ℕ in atTop, ∀ Q:ℕ, 0<Q→ Real.log (2*(Q:ℝ))≤n→
      ∀ J:Finset ℕ,
      (∀ E⊆J,∀ z:ZMod Q,(∀ X⊆E,∑ q∈X,(q:ZMod Q)⁻¹ ≠ z)→
        (E.card:ℝ)<2*Real.log (2*(Q:ℝ)) ∨
        (E.card:ℝ)≤28*(2*n:ℕ) ∨
        (E.card:ℝ)^3≤128*((2*n:ℕ):ℝ)^2*(2*(n:ℝ)^5)^2*Real.log (2*(Q:ℝ)))→
      (∀ X⊆J,X.Nonempty → ∑ q∈X,(q:ZMod Q)⁻¹ ≠ 0)→
      (J.card:ℝ)≤((n:ℝ)^5)/(D*Real.log (2*(n:ℝ)^5)) := by
  filter_upwards [eventual_zero_free_prime_column_fraction D hD,eventually_ge_atTop (1:ℕ)] with n hn hn1
  intro Q hQ hlog J hFourier hzero
  by_cases hJ:J.Nonempty
  · have hcard:=Finset.card_pos.mpr hJ
    obtain ⟨d,hd⟩:=hJ
    have h:=hFourier (J.erase d) (Finset.erase_subset _ _) (-(d:ZMod Q)⁻¹)
      (zero_free_erased_missing Q J (fun q=>(q:ZMod Q)⁻¹) hzero d hd)
    rw [Finset.card_erase_of_mem hd,Nat.cast_sub hcard,Nat.cast_one] at h
    push_cast at h
    apply hn J.card
    rcases h with h|h|h
    · exact Or.inl (h.trans_le (by linarith))
    · exact Or.inr (Or.inl (by linarith))
    · refine Or.inr (Or.inr (h.trans ?_))
      calc
        _≤128*(2*(n:ℝ))^2*(2*(n:ℝ)^5)^2*n:=mul_le_mul_of_nonneg_left hlog (by positivity)
        _=_:=by ring
  · rw [Finset.not_nonempty_iff_eq_empty.mp hJ,Finset.card_empty,Nat.cast_zero]
    apply div_nonneg (by positivity)
    apply mul_nonneg (by positivity)
    apply Real.log_nonneg
    have hnR:(1:ℝ)≤n:=by exact_mod_cast hn1
    have hh:1≤(n:ℝ)^5:=one_le_pow₀ hnR
    linarith

#print axioms eventual_prime_hole_omission_density
end Erdos287
