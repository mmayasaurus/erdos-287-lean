import DyadicEnergyBound
import ActualHighFourierFamily
open Filter
open scoped Topology BigOperators
namespace Erdos287

/-- Construct a common divisor count by taking the maximum over
    the finite range, then apply the dyadic power bound. -/
theorem dyadic_common_divisor_budget (M B k t:ℕ) (ht:0<t)
    (hM:M<2^(B+1)) (hB:B<t*(k+1))
    (hc:3*(48*t+1)^(48*t*2^(48*t))*2^(2*t)≤2^(2*t*k)) :
    ∃ R:ℕ,R^12≤2^k ∧ ∀ n:ℕ,0<n→n≤3*M^2→n.divisors.card≤R := by
  let S := Finset.Icc 1 (3*M^2)
  let R := S.sup (fun n=>n.divisors.card)
  refine ⟨R,?_,?_⟩
  · by_cases he:S.Nonempty
    · obtain ⟨n,hn,heq⟩ := Finset.exists_mem_eq_sup _ he (fun n=>n.divisors.card)
      change R^12≤2^k
      rw [show R=n.divisors.card from heq]
      exact dyadic_divisor_power M B k t n ht hM hB
        (by have := (Finset.mem_Icc.mp hn).1; omega) (Finset.mem_Icc.mp hn).2 hc
    · have h : S=∅ := Finset.not_nonempty_iff_eq_empty.mp he
      simp [R,h]
  · intro n hn hnM
    exact Finset.le_sup (s:=S) (f:=fun n=>n.divisors.card) (show n∈S from Finset.mem_Icc.mpr ⟨by omega,hnM⟩)

#print axioms dyadic_common_divisor_budget
end Erdos287

namespace Erdos287
/-- Choose the actual Fourier row budget without assuming a divisor
    count estimate or logarithmic threshold. -/
theorem eventual_dyadic_tall_rows (t Q:ℕ) (ht:0<t) :
    ∀ᶠ k:ℕ in atTop,∀ M B:ℕ,M<2^(B+1)→B<t*(k+1)→
    ∀ (rows:Finset ℕ) (J:ℕ→Finset ℕ),
      (∀ p∈rows,0<p ∧ p≤M ∧ M<p*p ∧ 2^k≤M/p)→
      (∀ p∈rows,∀ q∈rows,p≠q→p.Coprime q)→
      (∀ p∈rows,∀ j∈J p,0<j ∧ j≤M/p ∧ j.Coprime p)→
      (∀ p∈rows,∀ S⊆J p,S.Nonempty→(∑ j∈S,(j:ZMod p)⁻¹)≠0)→
      (Q:ℝ)*(∑ p∈rows,((J p).card:ℝ))≤M := by
  filter_upwards [eventually_scale_constants t Q ht] with k hk
  intro M B hM hB rows J hp hc hJ hz
  obtain ⟨hconst,he,h0,h1,h2⟩ := hk
  obtain ⟨R,hR,hdiv⟩ := dyadic_common_divisor_budget M B k t ht hM hB hconst
  let E : ℝ := ((t*(k+1)+2:ℕ):ℝ)
  let X : ℝ := (2:ℝ)^k
  have hR' : (R:ℝ)^12≤X := by dsimp [X]; exact_mod_cast hR
  obtain ⟨hT0,hT1,hT2⟩ := dyadic_thresholds (R:ℝ) E X Q
    (by positivity) (by dsimp [E]; positivity)
    (by dsimp [X]; exact one_le_pow₀ (by norm_num))
    (by positivity) hR' he h0 h1 h2
  have hheight : ∀ p∈rows,((M/p:ℕ):ℝ)≥X := by
    intro p hp'
    dsimp [X]
    exact_mod_cast (hp p hp').2.2.2
  have hsum : ∑ p∈rows,((M/p:ℕ):ℝ)≤M := by
    exact_mod_cast actual_high_height_sum rows M (fun p hp'=> (hp p hp').1) (fun p hp'=>(hp p hp').2.2.1) hc
  apply tall_family_support rows (fun p=>((J p).card:ℝ)) (fun p=>((M/p:ℕ):ℝ))
    (R:ℝ) E Q X M (by positivity) (by dsimp [E]; positivity) (by positivity)
    hT0 hT1 hT2 (fun p hp'=>by positivity) (fun p hp'=>by positivity) hheight _ hsum
  intro p hp'
  obtain ⟨hpp,hpm,hpp2,hph⟩ := hp p hp'
  letI : NeZero p := ⟨hpp.ne'⟩
  have hH : M/p≤p := (Nat.div_le_iff_le_mul hpp).2 (by omega)
  have hL : (M/p+2)*p≤3*M^2 := by
    have h := Nat.div_mul_le_self M p
    have hM1 : 1≤M := hpp.trans_le hpm
    nlinarith
  have hlog : Real.log (2*(p:ℝ))≤E := log_energy_le_dyadic p M B t k hpp hpm hM hB
  have hh := coprime_inverse_row_budget p (J p) (M/p) R hH (hJ p hp') (hz p hp')
    (fun n hn hnl=>hdiv n hn (hnl.trans hL))
  rcases hh with hh|hh|hh
  · exact Or.inl (hh.trans_le (by linarith))
  · exact Or.inr (Or.inl hh)
  · exact Or.inr (Or.inr (hh.trans (mul_le_mul_of_nonneg_left hlog (by positivity))))
#print axioms eventual_dyadic_tall_rows
end Erdos287
