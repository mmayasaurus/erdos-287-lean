import ShortHeightExponentBridge
open scoped BigOperators
namespace Erdos287
/-- For M with dyadic exponent B, short prime rows of height < H
    with H≤2^k occupy at most 12(k+1)/(B-k+1) of the entire
    denominator range, once B-k is sufficiently large. -/
theorem eventually_actual_short_prime_rows :
    ∃ L0:ℕ,∀ (P:Finset ℕ) (M H k B:ℕ),
      B=Nat.log 2 M→0<M→k≤B→L0≤B-k→H≤2^k→
      (∀ p∈P,p.Prime ∧ p≤M ∧ M/p<H)→
      ∑ p∈P,((M/p:ℕ):ℝ)≤(k+1:ℝ)*12*M/(B-k+1:ℕ) := by
  obtain ⟨L0,hL0⟩ := eventually_short_prime_height_bound
  refine ⟨L0,?_⟩
  intro P M H k B hB hM hk hL hH hP
  have hP' : ∀ p∈P,p.Prime ∧ B-k≤Nat.log 2 p ∧ Nat.log 2 p≤B := by
    intro p hp
    obtain ⟨hr,hle,hshort⟩ := hP p hp
    refine ⟨hr,short_row_exponent_lower M p H k B (B-k) hr.pos hshort ?_ hH (by omega),?_⟩
    · rw [hB]
      exact Nat.pow_log_le_self 2 hM.ne'
    · rw [hB]
      exact Nat.log_mono_right hle
  have h := hL0 P M (B-k) B hL hP'
  have he : B+1-(B-k)=k+1 := by omega
  rw [he] at h
  push_cast at h ⊢
  exact h
#print axioms eventually_actual_short_prime_rows
end Erdos287
