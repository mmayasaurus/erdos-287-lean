import TallRowBudget
import DivisorPowerBudget
open scoped BigOperators
namespace Erdos287
/-- The universal divisor estimate yields a usable common divisor
    bound whenever R^k dominates the explicit size limit. -/
theorem uniform_divisor_bound (k L R:ℕ) (hk:0<k)
    (hR:(k+1)^(k*2^k)*L≤R^k) :
    ∀ n:ℕ,0<n→n≤L→n.divisors.card≤R := by
  intro n hn hL
  have hh := (divisor_power_budget n k hn hk).trans
    ((Nat.mul_le_mul_left _ hL).trans hR)
  exact (Nat.pow_le_pow_iff_left hk.ne').mp hh

/-- Apply the Fourier theorem to every tall row using a single
    integer divisor budget and energy bound. -/
theorem actual_tall_fourier_family {I:Type*}
    (rows:Finset I) (p H:I→ℕ) (J:I→Finset ℕ)
    (k L R:ℕ) (E Q X W:ℝ)
    (hk:0<k) (hR:(k+1)^(k*2^k)*L≤R^k)
    (hE:0≤E) (hQ:0≤Q)
    (h0:2*E*Q≤X) (h1:28*(R:ℝ)*Q≤X) (h2:128*(R:ℝ)^2*E*Q^3≤X)
    (hp:∀ i∈rows,0<p i) (hH:∀ i∈rows,H i≤p i)
    (hL:∀ i∈rows,(H i+2)*p i≤L)
    (hlog:∀ i∈rows,Real.log (2*(p i:ℝ))≤E)
    (hX:∀ i∈rows,X≤(H i:ℝ))
    (hJ:∀ i∈rows,∀ j∈J i,0<j ∧ j≤H i ∧ j.Coprime (p i))
    (hzero:∀ i∈rows,∀ S⊆J i,S.Nonempty→(∑ j∈S,(j:ZMod (p i))⁻¹)≠0)
    (hW:∑ i∈rows,(H i:ℝ)≤W) :
    Q*(∑ i∈rows,((J i).card:ℝ))≤W := by
  apply tall_family_support rows (fun i=>((J i).card:ℝ)) (fun i=>(H i:ℝ))
    (R:ℝ) E Q X W (by positivity) hE hQ h0 h1 h2
    (fun i hi=>by positivity) (fun i hi=>by positivity) hX _ hW
  intro i hi
  letI : NeZero (p i) := ⟨(hp i hi).ne'⟩
  have hh := coprime_inverse_row_budget (p i) (J i) (H i) R (hH i hi)
    (hJ i hi) (hzero i hi) (fun n hn hnl=>uniform_divisor_bound k L R hk hR n hn (hnl.trans (hL i hi)))
  rcases hh with hh|hh|hh
  · exact Or.inl (hh.trans_le (by linarith [hlog i hi]))
  · exact Or.inr (Or.inl hh)
  · right; right
    exact hh.trans (mul_le_mul_of_nonneg_left (hlog i hi) (by positivity))

#print axioms uniform_divisor_bound
#print axioms actual_tall_fourier_family
end Erdos287
