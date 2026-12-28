import PrimeHoleActualDensity
import PrimeHoleFourierRate
open Filter
open scoped Topology BigOperators
namespace Erdos287
set_option maxHeartbeats 1000000
/-- The fraction of omitted columns in the prime bands of the
actual inverse row tends to zero, uniformly over prime-power Q
and all zero-free subsets. -/
theorem eventual_actual_prime_hole_density (D:ℕ) (hD:0<D):
    ∀ᶠ n:ℕ in atTop,∀ Q:ℕ,2*n^5≤Q→Real.log (2*(Q:ℝ))≤n→
      ∀ J:Finset ℕ,(∀ q∈J,q.Prime∧n^5<q∧q≤2*n^5∧q.Coprime Q)→
      (∀ X⊆J,X.Nonempty→(∑ q∈X,(q:ZMod Q)⁻¹) ≠ 0)→
      (J.card:ℝ)≤((n:ℝ)^5)/(D*Real.log (2*(n:ℝ)^5)) := by
  filter_upwards [eventual_zero_free_prime_column_fraction D hD,eventual_protected_fourier_slack,eventually_ge_atTop (2:ℕ)] with n hn hslack hn2
  intro Q hQ hlog J hJ hzero
  have hQ0:0<Q:=(show 0<2*n^5 by positivity).trans_le hQ
  let :NeZero Q:=⟨hQ0.ne'⟩
  obtain ⟨hR,_,_,_⟩:=hslack Q hQ hlog
  by_cases hJ0:J.Nonempty
  · have hc:=Finset.card_pos.mpr hJ0
    obtain ⟨d,hd⟩:=hJ0
    have hW:1<n^5:=(show 1<2^5 by decide).trans_le (Nat.pow_le_pow_left hn2 _)
    have h:=actual_prime_hole_density_bound Q (n^5) (2*n) J hW hQ hJ hR hzero d hd
    rw [Finset.card_erase_of_mem hd,Nat.cast_sub hc,Nat.cast_one] at h
    push_cast at h
    apply hn J.card
    rcases h with h|h|h
    · exact Or.inl (h.trans_le (by linarith))
    · exact Or.inr (Or.inl (by linarith))
    · refine Or.inr (Or.inr (h.trans ?_))
      calc
        _≤128*(2*(n:ℝ))^2*(2*(n:ℝ)^5)^2*n:=mul_le_mul_of_nonneg_left hlog (by positivity)
        _=_:=by ring
  · rw [Finset.not_nonempty_iff_eq_empty.mp hJ0,Finset.card_empty,Nat.cast_zero]
    apply div_nonneg (by positivity)
    apply mul_nonneg (by positivity)
    apply Real.log_nonneg
    have hnR:(1:ℝ)≤n:=by exact_mod_cast (show 1≤n by omega)
    have hh:1≤(n:ℝ)^5:=one_le_pow₀ hnR
    linarith
#print axioms eventual_actual_prime_hole_density
end Erdos287
