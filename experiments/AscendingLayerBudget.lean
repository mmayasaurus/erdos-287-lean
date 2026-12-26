import LayerSeedEligibility
import PairRefineActual
open scoped BigOperators
namespace Erdos287

/-- At an ascending grid threshold, every new usable denominator
must be at most the square of the current prime-power scale.
This follows if all cofactors are merely small, not from full
power-smoothness. It explains why a separate dilation is necessary
for the earliest stages. -/
theorem short_cofactor_early_barrier (P M a:ℕ) (C:Finset ℕ)
    (hC:∀ c∈C,c≤P ∧ a≤P*c) (ha:P*P<a) :
    C=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro c hc
  have h := (hC c hc).2
  have h' := Nat.mul_le_mul_left P (hC c hc).1
  omega

/-- Any cofactor at an ascending threshold that is at most that
threshold is automatically eligible (assuming p-coprimality).
This supplies a direct, non-smoothness-based upper-half branch. -/
theorem upper_ascending_eligible (p j c:ℕ) (hp:p.Prime) (hj:0<j)
    (hc:0<c) (hcop:c.Coprime p) (hsmall:c≤p^j) :
    p^j*c∣Nat.lcmUpto (p^j) ∧ ¬p^j*c∣Nat.lcmUpto (p^j-1) := by
  apply ascending_layer_exact p j c hp hj hc hcop
  exact fun q k hq hd=>(Nat.le_of_dvd hc hd).trans hsmall

/-- For a small-cofactor upper-half layer, the exact same new
prime-power denominator condition holds for every cofactor.
An available consecutive interval is therefore an eligible
candidate reservoir before the gap and residue constraints. -/
theorem upper_ascending_candidate_family (p j a M:ℕ) (hp:p.Prime) (hj:0<j)
    (hM:M≤p^j*p^j) (C:Finset ℕ)
    (hC:∀ c∈C,0<c ∧ c.Coprime p ∧ a≤p^j*c ∧ p^j*c≤M) :
    ∀ c∈C,p^j*c∣Nat.lcmUpto (p^j) ∧ ¬p^j*c∣Nat.lcmUpto (p^j-1) := by
  intro c hc
  have hh:=hC c hc
  exact upper_ascending_eligible p j c hp hj hh.1 hh.2.1
    (Nat.le_of_mul_le_mul_left (hh.2.2.2.trans hM) (pow_pos hp.pos _))
#print axioms short_cofactor_early_barrier
#print axioms upper_ascending_eligible
#print axioms upper_ascending_candidate_family
end Erdos287
