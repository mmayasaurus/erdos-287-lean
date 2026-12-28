import HighQuotientActualOmissions
import OmissionProductRelative
open Filter
open scoped Topology BigOperators
namespace Erdos287
set_option maxHeartbeats 1000000
/-- Uniform bound on omitted actual products in a maximum high mask.
No independent abstract zero-free condition is assumed: it follows
from the full high quotient and the square-root separation. -/
theorem eventual_high_quotient_product_density (R k C:ℕ) (hR:0<R) (hk:0<k) (hC:0<C):
    ∀ᶠ n:ℕ in atTop,∀ M B a p j:ℕ,
      B≤M→M≤B*B→p.Prime→B<p^j→j≤Nat.log p M→
      2*n^5≤p^(Nat.log p M-Nat.log p B)→
      Real.log (2*((p^(Nat.log p M-Nat.log p B):ℕ):ℝ))≤n→
      ∀ A E J:Finset ℕ,A⊆Finset.Icc a M→compactGapSafe A a M→
      (Nat.lcmUpto M/Nat.lcmUpto B∣∑ d∈A,Nat.lcmUpto M/d)→
      (∀ S⊆Finset.Icc a M,compactGapSafe S a M→
        (Nat.lcmUpto M/Nat.lcmUpto B∣∑ d∈S,Nat.lcmUpto M/d)→S.card≤A.card)→
      (∀ q∈J,q.Prime∧n^5<q∧q≤2*n^5∧q.Coprime p)→
      (∀ s∈E,0<s∧s.Coprime p)→
      (∀ s∈E,∀ q∈J,0<s*q∧s*q<(n^5)^(k+1)∧p^j*(s*q)∈Finset.Icc a M)→
      ((n:ℝ)^5)/(C*Real.log (2*(n:ℝ)^5))≤J.card→
      (R:ℝ)*(((E.product J).image (fun z=>p^j*z.1*z.2)∩(Finset.Icc a M\A)).card:ℝ)≤
        (((E.product J).image (fun z=>p^j*z.1*z.2)).card:ℝ) := by
  filter_upwards [eventual_bounded_product_omission_density R k C hR hk hC] with n hn
  intro M B a p j hB hBsq hp hj hje hQ hlog A E J hA hg hpass hmax hJ hE hsite hden
  let Q:=p^(Nat.log p M-Nat.log p B)
  let H:=Finset.Icc a M\A
  apply hn Q (p^j) hQ hlog (pow_pos hp.pos _) E J H ?_ ?_ ?_ hden
  · intro q hq
    obtain ⟨hpr,hlo,hhi,hcop⟩:=hJ q hq
    exact ⟨hpr,hlo,hhi,hcop.pow_right _⟩
  · intro s hs q hq
    exact ⟨(hsite s hs q hq).1,(hsite s hs q hq).2.1⟩
  · intro s hs
    let F:=J.filter (fun q=>p^j*s*q∈H)
    apply high_quotient_actual_omissions_zero_free M B a p j s A F hB hBsq hp hj hje (hE s hs).1 (hE s hs).2 hA hg hpass hmax
    intro q hq
    obtain ⟨hqJ,hqH⟩:=Finset.mem_filter.mp hq
    refine ⟨(hJ q hqJ).1.pos,(hJ q hqJ).2.2.2,?_⟩
    simpa only [mul_assoc] using hqH
#print axioms eventual_high_quotient_product_density
end Erdos287
