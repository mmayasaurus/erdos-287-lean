import WindowFractionalCount
open scoped BigOperators
namespace Erdos287

/-- If protected optional sites bracket a target at fixed size, an
exact fractional witness always exists with at most two nonbinary
coefficients. Every watched linear coefficient is unchanged when it
is zero on the optional sites. -/
theorem fixed_count_window_complete {I : Type*} [DecidableEq I]
    (w : ℕ→ℚ) (k n : ℕ) (hk : 0<k) (hkn : k≤n) (T : ℚ)
    (hlo : windowMass w k (n-k)≤T) (hhi : T≤windowMass w k 0)
    (z : I→ℕ→ℚ) (hz : ∀ q j,j<n→z q j=0) :
    ∃ f : ℕ→ℚ,
      (∀ j,0≤f j ∧ f j≤1) ∧
      (∑ j∈Finset.range n,f j)=k ∧
      (∑ j∈Finset.range n,w j*f j)=T ∧
      (∀ q,∑ j∈Finset.range n,z q j*f j=0) ∧
      (∃ i j,∀ d,d≠i→d≠j→f d=0∨f d=1) := by
  rcases protected_window_two_fractional w k (n-k) T hlo hhi with ⟨i,hi,he⟩|⟨i,hi,lam,h0,h1,hm,he⟩
  · let f := integralWindowCoeff i k
    refine ⟨f,?_,?_,?_,?_,0,0,?_⟩
    · intro j
      dsimp [f,integralWindowCoeff]
      split <;> norm_num
    · simpa [f,windowMass] using integral_window_sum (fun _=>1) i k n (by omega)
    · simpa [f,he] using integral_window_sum w i k n (by omega)
    · intro q
      apply Finset.sum_eq_zero
      intro j hj
      rw [hz q j (Finset.mem_range.mp hj),zero_mul]
    · intro d _ _
      dsimp [f,integralWindowCoeff]
      split <;> simp
  · let f := windowCoeff i k lam
    refine ⟨f,window_coeff_bounds i k lam h0 h1,?_,?_,?_,i,i+k,?_⟩
    · exact fixed_window_fractional_count i k n hk (by omega) lam
    · exact (fixed_window_fractional_mass w i k n hk (by omega) lam).trans hm
    · intro q
      apply Finset.sum_eq_zero
      intro j hj
      rw [hz q j (Finset.mem_range.mp hj),zero_mul]
    · exact fun d hd he=>window_coeff_binary i k d lam hd he

#print axioms fixed_count_window_complete
end Erdos287
