import CompactAllFinitePrimeTargets
import CompactRatDenClear
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Analysis.SpecificLimits.Basic
open scoped BigOperators Topology
open Filter
namespace Erdos287.FreeLayerLift
set_option maxHeartbeats 0

/-- One sequence approaches one while eventually avoiding every fixed
prime in its reduced denominator. This does not assert an exact sum. -/
theorem every_prime_diagonal :
    ∃ B:ℕ→ℕ,∃ S:ℕ→Finset ℕ,
      (∀ n, n+10<B n ∧ S n⊆Finset.Icc ((B n+4)/5) (B n) ∧ compactGapSafe (S n) ((B n+4)/5) (B n)) ∧
      (∀ p:ℕ,p.Prime→∀ᶠ n:ℕ in atTop,¬p∣(bandMass (S n)).den) ∧
      Tendsto (fun n=>(bandMass (S n):ℚ)) atTop (𝓝 1) := by
  have hex:∀ n:ℕ,∃ B>n+10,∃ S⊆Finset.Icc ((B+4)/5) B,compactGapSafe S ((B+4)/5) B ∧
      (∀ p:ℕ,p.Prime→p≤n→(p:ℤ)^(Nat.log p B)∣∑ d∈S,((evenD B/d:ℕ):ℤ)) ∧
      |bandMass S-1|≤(1:ℚ)/(n+10+1):=fun n=>by simpa [Nat.cast_add] using all_finite_prime_targets n (n+10)
  choose B hB S hS hg hdiv he using hex
  refine ⟨B,S,fun n=>⟨hB n,hS n,hg n⟩,?_,?_⟩
  · intro p hp
    filter_upwards [eventually_ge_atTop p] with n hn
    have hs:S n⊆Finset.Icc 2 (B n):=by
      intro d hd
      have hh:=Finset.mem_Icc.mp (hS n hd)
      exact Finset.mem_Icc.mpr ⟨by have :=hB n;omega,hh.2⟩
    exact bandMass_den_clear _ _ _ hs hp (hdiv n p hp hn)
  · have hlim:Tendsto (fun n:ℕ=> (1:ℚ)/(n+10+1)) atTop (𝓝 0):=by
      have ht:Tendsto (fun n:ℕ=>(n:ℚ)+10+1) atTop atTop:=
        tendsto_atTop_add_const_right _ 1 (tendsto_atTop_add_const_right _ 10 tendsto_natCast_atTop_atTop)
      exact tendsto_inv_atTop_zero.comp ht |>.congr (fun n=>by simp [one_div])
    have h0:Tendsto (fun n=>|bandMass (S n)-1|) atTop (𝓝 0):=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun n=>abs_nonneg _) he
    have hz:Tendsto (fun n=>bandMass (S n)-1) atTop (𝓝 0):=by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using h0.neg) h0
      · exact fun n=>neg_abs_le _
      · exact fun n=>le_abs_self _
    have ht:=hz.add_const (1:ℚ)
    simpa using ht

#print axioms every_prime_diagonal
end Erdos287.FreeLayerLift
