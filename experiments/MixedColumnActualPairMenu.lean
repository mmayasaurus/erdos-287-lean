import MixedPrimeColumnPairCoverage
import PrimeBandPairSweepMenu
open scoped BigOperators
namespace Erdos287
/-- The Fourier menu is a menu on actual denominator pairs,
with one omission per pair. Partners need not be prime cofactors. -/
theorem mixed_column_actual_pair_menu (M p j s W R:ℕ) (hp:p.Prime)
    (hs:0<s)(hsc:s.Coprime p)(hj:0<j∧j≤Nat.log p M)
    (J:Finset ℕ) (f:ℕ→ℕ) (hW:1<W) (hwp:2*W≤p)
    (hJ:∀ q∈J,q.Prime∧W<q∧q≤2*W∧q.Coprime p∧p^j*(s*q)≤M∧
      0<f q∧f q≤M∧(f q).factorization p<j)
    (hR:Real.log ((2*W+2)*p:ℕ)<((R:ℝ)+1)*Real.log W)
    (hN:2*Real.log (2*(p:ℝ))≤(J.card:ℝ))
    (hN2:28*(R:ℝ)<J.card)
    (hN3:128*(R:ℝ)^2*(2*(W:ℝ))^2*Real.log (2*(p:ℝ))<(J.card:ℝ)^3):
    let E:=J.image (fun q=>(p^j*(s*q),f q))
    let b:=p^(Nat.log p M-j)
    let w:=fun v:ℕ×ℕ=>((Nat.lcmUpto M/v.1:ℕ):ℤ)-(Nat.lcmUpto M/v.2:ℕ)
    (∀ v∈E,(b:ℤ)∣w v) ∧
    ∀ t:ZMod p,∃ F⊆E,∑ v∈F,(↑(w v/(b:ℤ)):ZMod p)=t := by
  classical
  let g:=fun q:ℕ=>(p^j*(s*q),f q)
  let E:=J.image g
  let b:=p^(Nat.log p M-j)
  let w:=fun v:ℕ×ℕ=>((Nat.lcmUpto M/v.1:ℕ):ℤ)-(Nat.lcmUpto M/v.2:ℕ)
  have hg:Function.Injective g:=by
    intro q r h
    have hh:=congrArg Prod.fst h
    dsimp [g] at hh
    exact Nat.eq_of_mul_eq_mul_left hs (Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) hh)
  obtain ⟨hd,hfull⟩:=mixed_prime_column_pair_coverage M p j s W R hp hs hsc hj J f hW hwp hJ hR hN hN2 hN3
  refine ⟨?_,?_⟩
  · intro v hv
    obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hv
    exact hd q hq
  · intro t
    obtain ⟨F,hF,ht⟩:=hfull t
    refine ⟨F.image g,Finset.image_subset_image hF,?_⟩
    rw [Finset.sum_image hg.injOn]
    exact ht
#print axioms mixed_column_actual_pair_menu
end Erdos287
