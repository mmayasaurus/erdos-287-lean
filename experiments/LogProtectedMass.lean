import ProtectedMassOutsideExceptions
import HarmonicMassBracket
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 1000000

/-- Replace two sums over enormous intervals by explicit logarithmic
conditions. The endpoint and top-power hypotheses remain necessary
for this sufficient construction. -/
theorem log_protected_mass_outside_exceptions (P:Finset ℕ) (a M K A B C L:ℕ) (z:ℚ)
    (ha:0<a) (hwide:2*a<M) (hA0:0<A)
    (hP:∀ p∈P,p.Prime) (hPne:P.Nonempty)
    (hA:∀ p∈P,4*p*P.card≤A)
    (hK:(64*A*P.card)^2≤K) (hKexp:16*A*2^P.card≤K)
    (hMK:16*P.card*K*A≤M) (hM:K*K<M)
    (hJ:32*A*(2*P.card+2*(P.card*Nat.log 2 M)+1)≤K)
    (hB:∀ p∈P,4*(p+2*P.card+1)≤B) (hC:∀ p∈P,p≤C)
    (hL:∀ p∈P,Nat.log p M+1≤L)
    (haE:a∉highPowerProductPool P B L) (hME:M∉highPowerProductPool P B L)
    (hgap:∀ p∈P,∀ q∈P,p≠q → ∀ (i j u v:ℕ),
      (1 ≤ i) → (i ≤ L) → (1 ≤ j) → (j ≤ L) → (0 < u) → (u ≤ B) → (0 < v) → (v ≤ B) →
      (M ≤ B*p^i) → (M ≤ B*q^j) → (u*p^i+1 ≠ v*q^j))
    (hhi:(z:ℝ)+((P.card*K+P.card*Nat.log 2 M:ℕ):ℝ)/a≤
      Real.log ((M+1:ℕ):ℝ)-Real.log (a:ℝ))
    (hlo:(Real.log (M:ℝ)-Real.log (a:ℝ)+(a:ℝ)⁻¹)/2+3/(a:ℝ)
      + ((3*(P.card*K+
        (2*(P.card*Nat.log 2 M)+1)*C*(P.card*Nat.log 2 M)) :ℕ):ℝ)/a≤(z:ℝ)) :
    ∃ S⊆Finset.Icc a M,gapSafe S a M ∧
      (∀ p∈P,p^Nat.log p M∣∑ n∈S,Nat.lcmUpto M/n) ∧
      |(∑ d∈S,(1:ℚ)/d)-z|≤((P.card*Nat.log 2 M+1:ℕ):ℚ)/a := by
  apply protected_mass_outside_exceptions P a M K A B C L z ha hwide hA0 hP hPne hA hK hKexp hMK hM hJ hB hC hL haE hME hgap
  · apply (Rat.cast_le (K:=ℝ)).mp
    push_cast
    simp only [one_div]
    push_cast at hhi
    have hh:=full_interval_log_lower a M ha (by omega)
    push_cast at hh
    exact hhi.trans hh
  · apply (Rat.cast_le (K:=ℝ)).mp
    push_cast
    simp only [one_div]
    have h1:=alternating_baseline_upper a M ha (by omega)
    have h2:=full_interval_log_upper a M ha (by omega)
    push_cast at hlo
    linarith
#print axioms log_protected_mass_outside_exceptions
end Erdos287
