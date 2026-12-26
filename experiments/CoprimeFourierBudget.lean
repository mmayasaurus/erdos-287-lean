import LogFourierBudget
open scoped BigOperators
namespace Erdos287
/-- Fully instantiated inverse weights, including composite and
    prime-power moduli. The only remaining quantitative input is a
    bound on divisor counts in the indicated finite range. -/
theorem coprime_inverse_row_budget (p:ℕ) [NeZero p]
    (J:Finset ℕ) (H R:ℕ) (hH:H≤p)
    (hJ:∀ j∈J,0<j ∧ j≤H ∧ j.Coprime p)
    (hzero:∀ S⊆J,S.Nonempty→(∑ j∈S,(j:ZMod p)⁻¹)≠0)
    (hdiv:∀ n:ℕ,0<n→n≤(H+2)*p→n.divisors.card≤R) :
    (J.card:ℝ)<2*Real.log (2*(p:ℝ)) ∨
    (J.card:ℝ)≤28*R ∨
    (J.card:ℝ)^3≤128*(R:ℝ)^2*(H:ℝ)^2*Real.log (2*(p:ℝ)) := by
  apply log_inverse_row_budget p J (fun j=>(j:ZMod p)⁻¹) H R hH _ hzero hdiv
  intro j hj
  exact ⟨(hJ j hj).1,(hJ j hj).2.1,ZMod.coe_mul_inv_eq_one j (hJ j hj).2.2⟩
#print axioms coprime_inverse_row_budget
end Erdos287
