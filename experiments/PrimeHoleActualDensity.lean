import ProtectedPrimeTargetCoverage
import PrimeHoleMissingZero
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 1000000
theorem actual_prime_hole_density_bound (Q W R:ℕ) [NeZero Q] (J:Finset ℕ)
    (hW:1<W) (hQ:2*W≤Q)
    (hJ:∀ q∈J,q.Prime ∧ W<q ∧ q≤2*W ∧ q.Coprime Q)
    (hR:Real.log ((2*W+2)*Q:ℕ)<((R:ℝ)+1)*Real.log W)
    (hzero:∀ S⊆J,S.Nonempty→(∑ q∈S,(q:ZMod Q)⁻¹) ≠ 0)
    (d:ℕ) (hd:d∈J):
    ((J.erase d).card:ℝ)<2*Real.log (2*(Q:ℝ)) ∨
      ((J.erase d).card:ℝ)≤28*R ∨
      ((J.erase d).card:ℝ)^3≤128*(R:ℝ)^2*(2*(W:ℝ))^2*Real.log (2*(Q:ℝ)) := by
  classical
  by_contra! hn
  obtain ⟨h1,h2,h3⟩:=hn
  have hE:∀ q∈J.erase d,q.Prime ∧ W<q ∧ q≤2*W ∧ q.Coprime Q:=
    fun q hq=>hJ q (Finset.mem_of_mem_erase hq)
  have hfull:=protected_prime_target_coverage Q W R (J.erase d) hW hQ hE hR h1 h2 h3
  obtain ⟨S,hS,hEq⟩:=hfull (-(d:ZMod Q)⁻¹)
  exact zero_free_erased_missing Q J (fun q=>(q:ZMod Q)⁻¹) hzero d hd S hS hEq
#print axioms actual_prime_hole_density_bound
end Erdos287
