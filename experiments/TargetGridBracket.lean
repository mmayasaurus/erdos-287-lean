import TargetGridData
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem floor_reciprocal_sum_bounds (S:Finset ℕ) (Q:ℕ) (hQ:0 < Q)
    (hS:∀ d∈S,0 < d) :
    ((∑ d∈S,Q/d:ℕ):ℚ)/Q  ≤  (∑ d∈S,(1:ℚ)/d) ∧
      (∑ d∈S,(1:ℚ)/d)  ≤  ((∑ d∈S,Q/d:ℕ)+S.card:ℕ)/(Q:ℚ) := by
  have hQ' : 0 < (Q:ℚ) := by exact_mod_cast hQ
  have hlo : ∀ d∈S,((Q/d:ℕ):ℚ)  ≤  (Q:ℚ)/d := by
    intro d hd
    apply (le_div_iff₀ (by exact_mod_cast hS d hd : 0 < (d:ℚ))).mpr
    exact_mod_cast Nat.div_mul_le_self Q d
  have hhi : ∀ d∈S,(Q:ℚ)/d  ≤  (Q/d:ℕ)+1 := by
    intro d hd
    apply (div_le_iff₀ (by exact_mod_cast hS d hd : 0 < (d:ℚ))).mpr
    have he:Q < (Q/d+1)*d:=by
      have h1:=Nat.mod_add_div Q d
      have h2:=Nat.mod_lt Q (hS d hd)
      nlinarith
    exact_mod_cast he.le
  have he : (∑ d∈S,(Q:ℚ)/d)=Q*(∑ d∈S,(1:ℚ)/d) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d hd
    ring
  -- h1 and h2 involve the sum of Q/d, so use multiplication
  -- with Q rather than reducing any rational sum.
  constructor
  · apply (div_le_iff₀ hQ').mpr
    have h:=Finset.sum_le_sum hlo
    rw [←Nat.cast_sum,he] at h
    simpa [mul_comm] using h
  · apply (le_div_iff₀ hQ').mpr
    have h:=Finset.sum_le_sum hhi
    rw [he,Finset.sum_add_distrib,←Nat.cast_sum] at h
    simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at h
    push_cast
    simpa [mul_comm] using h

#print axioms floor_reciprocal_sum_bounds
end Erdos287
