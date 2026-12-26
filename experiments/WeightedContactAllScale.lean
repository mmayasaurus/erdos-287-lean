import LargeContactWeightExact
import ActualWeightedContact
open scoped BigOperators
namespace Erdos287

/-- The weighted prime adjacency sum on an interval equals the
    unfiltered high-log divisor correlation, with zero contribution
    outside the genuine contact set. -/
theorem contact_weight_exact_sum
    (I : Finset ℕ) (M Y : ℕ)
    (hY : M<Y*Y) (hI : ∀ n∈I,0<n ∧ n+1≤M) :
    let C := I.filter (fun i=>
      (∃ p∈i.primeFactors,Y≤p) ∧ (∃ q∈(i+1).primeFactors,Y≤q))
    (∑ i∈I,highLogWeight Y i*highLogWeight Y (i+1)) =
      ∑ i∈C,highLogWeight Y i*highLogWeight Y (i+1) := by
  classical
  dsimp only
  symm
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i hi
  split_ifs with h
  · rfl
  · have hz : (highLogWeight Y i=0 ∨ highLogWeight Y (i+1)=0) := by
      by_cases h1 : ∃ p∈i.primeFactors,Y≤p
      · right
        apply high_log_weight_zero
        intro p hp
        by_contra! hge
        exact h ⟨h1,p,hp,hge⟩
      · left
        apply high_log_weight_zero
        intro p hp
        by_contra! hge
        exact h1 ⟨p,hp,hge⟩
    rcases hz with hz|hz <;> simp [hz]

/-- Substitute the exact small-factor logarithm identity to express
    the entire high-prime contact sum using four shifted sums. -/
theorem actual_shifted_divisor_identity (I : Finset ℕ) (Y : ℕ)
    (hI : ∀ i : ℕ, i ∈ I → 0 < i) :
    let b := fun n : ℕ=>∑ p∈n.primeFactors.filter (fun p=>¬Y≤p),
      (n.factorization p:ℝ)*Real.log p
    (∑ i∈I,highLogWeight Y i*highLogWeight Y (i+1)) =
      (∑ i∈I,Real.log i*Real.log (i+1)) -
      (∑ i∈I,b i*Real.log (i+1)) -
      (∑ i∈I,Real.log i*b (i+1)) +
      (∑ i∈I,b i*b (i+1)) := by
  classical
  dsimp only
  let b := fun n : ℕ=>∑ p∈n.primeFactors.filter (fun p=>¬Y≤p),
    (n.factorization p:ℝ)*Real.log p
  have he : (∑ i∈I,highLogWeight Y i*highLogWeight Y (i+1)) =
      ∑ i∈I,(Real.log i-b i)*(Real.log (i+1)-b (i+1)) := by
    apply Finset.sum_congr rfl
    intro i hi
    change highLogWeight Y i*highLogWeight Y (i+1)=(Real.log i-b i)*(Real.log (i+1)-b (i+1))
    rw [highLogWeight,highLogWeight,log_factor_split i Y (hI i hi).ne',
      log_factor_split (i+1) Y (Nat.succ_ne_zero i)]
    simp [b]
  rw [he]
  exact contact_correlation_expansion I (fun i=>Real.log i) (fun i=>Real.log (i+1)) b (fun i=>b (i+1))

#print axioms contact_weight_exact_sum
#print axioms actual_shifted_divisor_identity
end Erdos287
