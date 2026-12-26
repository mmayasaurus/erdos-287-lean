import ActualHighFourierFamily
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
open scoped BigOperators
open Filter
namespace Erdos287

/-- A dyadic band of large prime rows contributes little support
    if its cardinality is controlled by prime counting. -/
theorem dyadic_row_band (P:Finset ℕ) (M b:ℕ) (C:ℝ)
    (hP:∀ p∈P,2^b≤p)
    (hc:(P.card:ℝ)≤C*(2:ℝ)^(b+1)/(b+1:ℝ)) :
    ∑ p∈P,((M/p:ℕ):ℝ)≤2*C*(M:ℝ)/(b+1:ℝ) := by
  have hbase : (0:ℝ)<(2:ℝ)^b := by positivity
  have hbound : ∀ p∈P,((M/p:ℕ):ℝ)≤(M:ℝ)/(2:ℝ)^b := by
    intro p hp
    have hpos : 0<p := (Nat.pow_pos (by decide : 0<2)).trans_le (hP p hp)
    have hm : ((M/p:ℕ):ℝ)*(p:ℝ)≤M := by exact_mod_cast Nat.div_mul_le_self M p
    have h2 : (2:ℝ)^b≤p := by exact_mod_cast hP p hp
    apply (le_div_iff₀ hbase).2
    exact (mul_le_mul_of_nonneg_left h2 (by positivity)).trans hm
  calc
    _≤∑ _p∈P,(M:ℝ)/(2:ℝ)^b := Finset.sum_le_sum hbound
    _=(P.card:ℝ)*((M:ℝ)/(2:ℝ)^b) := by simp [nsmul_eq_mul]
    _≤(C*(2:ℝ)^(b+1)/(b+1:ℝ))*((M:ℝ)/(2:ℝ)^b) := mul_le_mul_of_nonneg_right hc (by positivity)
    _=_ := by rw [pow_succ]; field_simp <;> ring

/-- Sum disjoint dyadic bands covering the short rows. -/
theorem dyadic_short_budget (P:Finset ℕ) (rows:Finset ℕ) (band:ℕ→Finset ℕ)
    (M L:ℕ) (C:ℝ) (hC:0≤C)
    (hcov:P⊆rows.biUnion band) (hd:(rows:Set ℕ).PairwiseDisjoint band)
    (hL:∀ b∈rows,L≤b)
    (hP:∀ b∈rows,∀ p∈band b,2^b≤p)
    (hc:∀ b∈rows,((band b).card:ℝ)≤C*(2:ℝ)^(b+1)/(b+1:ℝ)) :
    ∑ p∈P,((M/p:ℕ):ℝ)≤(rows.card:ℝ)*2*C*M/(L+1:ℝ) := by
  classical
  have hsum : ∑ p∈rows.biUnion band,((M/p:ℕ):ℝ)≤
      ∑ b∈rows,∑ p∈band b,((M/p:ℕ):ℝ) := by
    rw [Finset.sum_biUnion hd]
  calc
    _≤∑ p∈rows.biUnion band,((M/p:ℕ):ℝ) := Finset.sum_le_sum_of_subset_of_nonneg hcov (by intros; positivity)
    _≤_ := hsum
    _≤∑ b∈rows,2*C*M/(L+1:ℝ) := Finset.sum_le_sum (fun b hb=>by
      apply (dyadic_row_band (band b) M b C (hP b hb) (hc b hb)).trans
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast Nat.add_le_add_right (hL b hb) 1))
    _=_ := by simp [nsmul_eq_mul]; ring

#print axioms dyadic_row_band
#print axioms dyadic_short_budget
end Erdos287
