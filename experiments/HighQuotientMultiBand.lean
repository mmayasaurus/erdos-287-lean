import HighQuotientActualOmissions
import OmissionBandAggregation
import PrimeHolePolynomialBand
import PrimeHoleOmissionRatio
open Filter
open scoped Topology BigOperators
namespace Erdos287
set_option maxHeartbeats 2000000
/-- Arbitrarily many disjoint prime bands, each with its own
multiplier interval, can be aggregated at bounded polynomial height.
The number of bands need not be fixed. -/
theorem eventual_high_quotient_multiband_density (R k C t:ℕ) (hR:0<R) (hk:0<k) (hC:0<C):
    ∀ᶠ n:ℕ in atTop,∀ M B a p j:ℕ,
      B≤M→M≤B*B→p.Prime→B<p^j→j≤Nat.log p M→
      Real.log (2*((p^(Nat.log p M-Nat.log p B):ℕ):ℝ))≤n→
      ∀ A I:Finset ℕ,∀ E J:ℕ→Finset ℕ,
      A⊆Finset.Icc a M→compactGapSafe A a M→
      (Nat.lcmUpto M/Nat.lcmUpto B∣∑ d∈A,Nat.lcmUpto M/d)→
      (∀ S⊆Finset.Icc a M,compactGapSafe S a M→
        (Nat.lcmUpto M/Nat.lcmUpto B∣∑ d∈S,Nat.lcmUpto M/d)→S.card≤A.card)→
      (↑I:Set ℕ).PairwiseDisjoint J→
      (∀ W∈I,n^5≤W∧W≤n^t∧2*W≤p^(Nat.log p M-Nat.log p B))→
      (∀ W∈I,∀ q∈J W,q.Prime∧W<q∧q≤2*W∧q.Coprime p)→
      (∀ W∈I,∀ s∈E W,0<s∧s.Coprime p)→
      (∀ W∈I,∀ s∈E W,∀ q∈J W,0<s*q∧s*q<(n^5)^(k+1)∧p^j*(s*q)∈Finset.Icc a M)→
      (∀ W∈I,(W:ℝ)/(C*Real.log (2*(W:ℝ)))≤(J W).card)→
      (R:ℝ)*((I.biUnion (fun W=>(E W ×ˢ J W).image (fun z=>p^j*z.1*z.2))∩(Finset.Icc a M\A)).card:ℝ)≤
        ((I.biUnion (fun W=>(E W ×ˢ J W).image (fun z=>p^j*z.1*z.2))).card:ℝ) := by
  let D:=R*k*k*C
  have hD:0<D:=by dsimp [D];positivity
  filter_upwards [eventual_variable_prime_hole_density D hD,eventual_fixed_polynomial_band_log t,eventually_ge_atTop (2:ℕ)] with n hn hpoly hn2
  intro M B a p j hB hBsq hp hj hje hlog A I E J hA hg hpass hmax hdis hband hJ hE hsite hden
  let Q:=p^(Nat.log p M-Nat.log p B)
  let H:=Finset.Icc a M\A
  let F:=fun W=>(E W ×ˢ J W).image (fun z=>p^j*z.1*z.2)
  have hW0:1<n^5:=(show 1<2^5 by decide).trans_le (Nat.pow_le_pow_left hn2 _)
  have hX:(n^5)^(k+1)-1<(n^5)^(k+1):=Nat.sub_lt (by positivity) (by decide)
  have hlocal:∀ W∈I,R*k*(F W∩H).card≤(F W).card:=by
    intro W hW
    have hW1:1<W:=hW0.trans_le (hband W hW).1
    have hloc:∀ s∈E W,D*((J W).filter (fun q=>p^j*s*q∈H)).card≤C*(J W).card:=by
      intro s hs
      let K:=(J W).filter (fun q=>p^j*s*q∈H)
      have hzero:∀ X⊆K,X.Nonempty→(∑ q∈X,(q:ZMod Q)⁻¹)≠0:=by
        apply high_quotient_actual_omissions_zero_free M B a p j s A K hB hBsq hp hj hje (hE W hW s hs).1 (hE W hW s hs).2 hA hg hpass hmax
        intro q hq
        obtain ⟨hqJ,hqH⟩:=Finset.mem_filter.mp hq
        exact ⟨(hJ W hW q hqJ).1.pos,(hJ W hW q hqJ).2.2.2,by simpa only [mul_assoc] using hqH⟩
      have hsmall:=hn W Q (hband W hW).1 (hband W hW).2.2 hlog (hpoly W hW1 (hband W hW).2.1) K
        (fun q hq=>by
          obtain ⟨hpr,hl,hu,hco⟩:=hJ W hW q (Finset.mem_filter.mp hq).1
          exact ⟨hpr,hl,hu,hco.pow_right _⟩) hzero
      exact_mod_cast (prime_hole_relative_density Q W D C hD hC hW1 (J W) K (hden W hW) hsmall)
    have hb:=bounded_multiplicity_omission_rate (E W) (J W) H (p^j) (n^5) ((n^5)^(k+1)-1) k D C
      (pow_pos hp.pos _) hW0 (fun q hq=>⟨(hJ W hW q hq).1,((hband W hW).1.trans (hJ W hW q hq).2.1.le)⟩)
      (fun s hs q hq=>⟨(hsite W hW s hs q hq).1,by have hh:=(hsite W hW s hs q hq).2.1;omega⟩) hX hloc
    change D*(F W∩H).card≤C*k*(F W).card at hb
    have he:D=C*k*(R*k):=by dsimp [D];ring
    rw [he,mul_assoc] at hb
    exact Nat.le_of_mul_le_mul_left hb (by positivity)
  have hglobal:=multiband_omission_rate I H E J (p^j) (n^5) ((n^5)^(k+1)-1) k (R*k) (pow_pos hp.pos _) hW0 hX
    (fun W hW q hq=>⟨(hJ W hW q hq).1,(hband W hW).1.trans (hJ W hW q hq).2.1.le⟩)
    (fun W hW s hs q hq=>⟨(hsite W hW s hs q hq).1,by have hh:=(hsite W hW s hs q hq).2.1;omega⟩) hdis hlocal
  have hglobal':k*(R*((I.biUnion F)∩H).card)≤k*(I.biUnion F).card:=by
    simpa only [F,mul_assoc,mul_left_comm,mul_comm] using hglobal
  have hh:=Nat.le_of_mul_le_mul_left hglobal' hk
  exact_mod_cast hh
#print axioms eventual_high_quotient_multiband_density
end Erdos287
