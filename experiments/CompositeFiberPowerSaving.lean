import CompositePowerFiber
import Mathlib.Data.Nat.Factorization.Basic
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 300000
/-- For fixed exponent j, the complete composite root fiber has
arbitrarily small power growth in the modulus. -/
theorem composite_factor_power_saving (A j k : ℕ) [NeZero A]
    (hj : 0 < j) (hk : 0 < k) :
    ((2*j)^A.primeFactors.card)^k ≤
      ((2*j)^k)^((2*j)^k)*A := by
  classical
  let B := (2*j)^k
  let S := A.primeFactors.filter (fun p => p<B)
  let T := A.primeFactors.filter (fun p => B≤p)
  have hS : S.card ≤ B := by
    have hsub : S ⊆ Finset.range B := by
      intro p hp
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
    simpa using Finset.card_le_card hsub
  have hT : B^T.card ≤ A := by
    calc
      B^T.card = ∏ p∈T,B := by simp
      _ ≤ ∏ p∈T,p := Finset.prod_le_prod' (fun p hp => (Finset.mem_filter.mp hp).2)
      _ ≤ ∏ p∈A.primeFactors,p := Finset.prod_le_prod_of_subset_of_one_le'
        (Finset.filter_subset _ _) (fun p hp _ => (Nat.prime_of_mem_primeFactors hp).one_lt.le)
      _ ≤ A := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne A)) (Nat.prod_primeFactors_dvd A)
  have hcover : S ∪ T = A.primeFactors := by
    ext p
    simp only [S,T,Finset.mem_union,Finset.mem_filter]
    constructor
    · rintro (⟨hp,_⟩|⟨hp,_⟩) <;> exact hp
    · intro hp; by_cases h:p<B
      · exact Or.inl ⟨hp,h⟩
      · exact Or.inr ⟨hp,by omega⟩
  have hdisj : Disjoint S T := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    have h1 : p<B := (Finset.mem_filter.mp hp).2
    have h2 : B≤p := (Finset.mem_filter.mp hq).2
    omega
  have hcard : A.primeFactors.card = S.card+T.card := by rw [←hcover,Finset.card_union_of_disjoint hdisj]
  have hB : 0<B := by dsimp [B]; positivity
  calc
    ((2*j)^A.primeFactors.card)^k = B^A.primeFactors.card := by dsimp [B]; rw [←pow_mul,←pow_mul,mul_comm A.primeFactors.card k]
    _ = B^S.card * B^T.card := by rw [hcard,pow_add]
    _ ≤ B^B * A := Nat.mul_le_mul (Nat.pow_le_pow_right hB hS) hT
    _ = _ := rfl
theorem composite_fiber_power_saving (A j k : ℕ) [NeZero A]
    (hj : 0 < j) (hk : 0 < k) (a : (ZMod A)ˣ) :
    ((Finset.univ.filter (fun x : (ZMod A)ˣ => x^j=a)).card)^k ≤
      ((2*j)^k)^((2*j)^k)*A :=
  (Nat.pow_le_pow_left (composite_unit_power_fiber A j hj a) _).trans
    (composite_factor_power_saving A j k hj hk)

#print axioms composite_factor_power_saving
#print axioms composite_fiber_power_saving
end Erdos287
