import CoprimeFourierBudget
open scoped BigOperators
namespace Erdos287

/-- A common height threshold turns the cubic Fourier budget into
    a uniformly small fraction of each tall row. -/
theorem tall_row_support (N H R E Q X : ℝ)
    (hN:0≤N) (hH:0≤H) (hR:0≤R) (hE:0≤E) (hQ:0≤Q)
    (hX:X≤H) (h0:2*E*Q≤X) (h1:28*R*Q≤X)
    (h2:128*R^2*E*Q^3≤X)
    (h:N<2*E ∨ N≤28*R ∨ N^3≤128*R^2*H^2*E) :
    Q*N≤H := by
  rcases h with h|h|h
  · have hh := mul_le_mul_of_nonneg_left h.le hQ
    nlinarith
  · have hh := mul_le_mul_of_nonneg_left h hQ
    nlinarith
  · have hc : (Q*N)^3≤H^3 := calc
      _ = Q^3*N^3 := by ring
      _ ≤ Q^3*(128*R^2*H^2*E) := mul_le_mul_of_nonneg_left h (by positivity)
      _ = (128*R^2*E*Q^3)*H^2 := by ring
      _ ≤ X*H^2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
      _ ≤ H*H^2 := mul_le_mul_of_nonneg_right hX (sq_nonneg _)
      _ = H^3 := by ring
    exact (pow_le_pow_iff_left₀ (by positivity) hH (by decide)).mp hc

theorem tall_family_support {I:Type*} (rows:Finset I)
    (N H : I→ℝ) (R E Q X W:ℝ)
    (hR:0≤R) (hE:0≤E) (hQ:0≤Q)
    (h0:2*E*Q≤X) (h1:28*R*Q≤X) (h2:128*R^2*E*Q^3≤X)
    (hN:∀ i∈rows,0≤N i) (hH:∀ i∈rows,0≤H i)
    (hX:∀ i∈rows,X≤H i)
    (hD:∀ i∈rows,N i<2*E ∨ N i≤28*R ∨ (N i)^3≤128*R^2*(H i)^2*E)
    (hW:∑ i∈rows,H i≤W) :
    Q*(∑ i∈rows,N i)≤W := by
  rw [Finset.mul_sum]
  exact (Finset.sum_le_sum (fun i hi=>tall_row_support (N i) (H i) R E Q X
    (hN i hi) (hH i hi) hR hE hQ (hX i hi) h0 h1 h2 (hD i hi))).trans hW

#print axioms tall_row_support
#print axioms tall_family_support
end Erdos287
