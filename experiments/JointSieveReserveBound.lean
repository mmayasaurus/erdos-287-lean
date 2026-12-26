import JointSieveDensity
open scoped BigOperators
namespace Erdos287

/-- The inclusion-exclusion count yields an explicit lower bound
on the available reserve, with no prime product in the error term. -/
theorem joint_sieve_reserve_bound {α:Type*} [Fintype α] [DecidableEq α]
    (P:Finset ℕ) (S:ℕ→Finset α) (X:ℚ) (hX:0≤X)
    (hP:∀ p∈P,2≤p)
    (herr:∀ T∈P.powerset,
      |((T.inf S).card:ℚ)-X*∏ p∈T,(1:ℚ)/p|≤1) :
    X/(P.card+1:ℕ)-(2:ℚ)^P.card≤((P.inf fun p=>(S p)ᶜ).card:ℚ) := by
  have h:=joint_sieve_error P S (fun p=>(1:ℚ)/p) X herr
  have hd:=distinct_moduli_density P hP
  have hmul:=mul_le_mul_of_nonneg_left hd hX
  have hh: X/(P.card+1:ℕ)=X*(1/(P.card+1:ℕ)):=by ring
  rw [hh]
  have he: -(2:ℚ)^P.card≤((P.inf fun p=>(S p)ᶜ).card:ℚ)-X*∏ p∈P,(1-1/(p:ℚ)):=(abs_le.mp h).1
  linarith
#print axioms joint_sieve_reserve_bound
end Erdos287
