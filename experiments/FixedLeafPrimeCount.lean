import AnchorQuantitativePrimeBand
import BandEntropyCharge
open scoped BigOperators
namespace Erdos287

/-- The ordinary prime number theorem gives a quantitative supply
of exactly J-sized cofactor children in any sufficiently large pool.
The integer J is fixed before the threshold is selected. -/
theorem eventually_fixed_child_count (J:ℕ) (hJ:0<J) :
    ∃ B:ℕ,∀ n≥B, ∃ P:Finset ℕ,
      ((1:ℝ)/(2*(J:ℝ)*(J+1)))*(n:ℝ)≤(P.card:ℝ)*Real.log n ∧
      ∀ p∈P,p.Prime ∧ n/p=J := by
  have hj:(0:ℝ)<J:=by exact_mod_cast hJ
  have hc:0<(1:ℝ)/((J:ℝ)+1):=by positivity
  have hcd:(1:ℝ)/((J:ℝ)+1)<1/(J:ℝ):=
    one_div_lt_one_div_of_lt hj (by linarith)
  have hd:(1:ℝ)/(J:ℝ)≤1:=by
    apply (div_le_iff₀ hj).2
    rw [one_mul]
    exact_mod_cast (show 1≤J by omega)
  obtain ⟨B,hB⟩:=eventually_prime_count_band _ _ hc hcd hd
  refine ⟨B,?_⟩
  intro n hn
  obtain ⟨P,hP,hpr⟩:=hB n hn
  refine ⟨P,?_,?_⟩
  · have hEq:((1/(J:ℝ)-1/((J:ℝ)+1))/2)=1/(2*(J:ℝ)*(J+1)):=by field_simp; ring
    rw [←hEq]
    exact hP
  · intro p hp
    obtain ⟨hprime,hl,hu⟩:=hpr p hp
    have hlo:(p:ℝ)*(J:ℝ)≤n:=by
      rw [div_mul_eq_mul_div,one_mul] at hu
      exact (le_div_iff₀ hj).mp hu
    have hhi:(n:ℝ)<(p:ℝ)*((J:ℝ)+1):=by
      rw [div_mul_eq_mul_div,one_mul] at hl
      exact (div_lt_iff₀ (by positivity)).mp hl
    have h1:p*J≤n:=by exact_mod_cast hlo
    have h2:n<p*(J+1):=by exact_mod_cast hhi
    refine ⟨hprime,le_antisymm ?_ ?_⟩
    · have h:= (Nat.div_lt_iff_lt_mul hprime.pos).2 (by simpa [Nat.mul_comm] using h2)
      omega
    · exact (Nat.le_div_iff_mul_le hprime.pos).2 (by simpa [Nat.mul_comm] using h1)
#print axioms eventually_fixed_child_count
end Erdos287
