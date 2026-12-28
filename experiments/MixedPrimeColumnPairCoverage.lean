import MixedPairDigitValue
import ProtectedPrimeTargetCoverage
open scoped BigOperators
namespace Erdos287
/-- Match each protected prime carrier to a lower-layer partner.
Its normalized difference is exactly the original inverse-prime
weight (up to one invertible scalar), so Croot's Fourier
coverage transfers without the p−1 linear supply cost. -/
theorem mixed_prime_column_pair_coverage (M p j s W R:ℕ) (hp:p.Prime)
    (hs:0<s)(hsc:s.Coprime p)(hj:0<j∧j≤Nat.log p M)
    (J:Finset ℕ) (f:ℕ→ℕ) (hW:1<W) (hwp:2*W≤p)
    (hJ:∀ q∈J,q.Prime∧W<q∧q≤2*W∧q.Coprime p∧p^j*(s*q)≤M∧
      0<f q∧f q≤M∧(f q).factorization p<j)
    (hR:Real.log ((2*W+2)*p:ℕ)<((R:ℝ)+1)*Real.log W)
    (hN:2*Real.log (2*(p:ℝ))≤(J.card:ℝ))
    (hN2:28*(R:ℝ)<J.card)
    (hN3:128*(R:ℝ)^2*(2*(W:ℝ))^2*Real.log (2*(p:ℝ))<(J.card:ℝ)^3):
    let b:=p^(Nat.log p M-j)
    let w:=fun q:ℕ=>((Nat.lcmUpto M/(p^j*(s*q)):ℕ):ℤ)-(Nat.lcmUpto M/(f q):ℕ)
    (∀ q∈J,(b:ℤ)∣w q)∧
    ∀ t:ZMod p,∃ F⊆J,∑ q∈F,(↑(w q/(b:ℤ)):ZMod p)=t := by
  letI : Fact p.Prime:=⟨hp⟩
  letI : NeZero p:=⟨hp.ne_zero⟩
  let b:=p^(Nat.log p M-j)
  let w:=fun q:ℕ=>((Nat.lcmUpto M/(p^j*(s*q)):ℕ):ℤ)-(Nat.lcmUpto M/(f q):ℕ)
  have hu0:((Nat.lcmUpto M/p^Nat.log p M:ℕ):ZMod p)≠0:=protected_lcm_unit M p hp
  have hs0:(s:ZMod p)≠0:=by intro hz;have hh:=ZMod.coe_mul_inv_eq_one s hsc;rw [hz,zero_mul] at hh;exact zero_ne_one hh
  let u:=((Nat.lcmUpto M/p^Nat.log p M:ℕ):ZMod p)*(s:ZMod p)⁻¹
  have hu:u≠0:=mul_ne_zero hu0 (inv_ne_zero hs0)
  have hdigit:∀ q∈J,(b:ℤ)∣w q∧(↑(w q/(b:ℤ)):ZMod p)=u*(q:ZMod p)⁻¹:=by
    intro q hq
    obtain ⟨hpq,hlo,hhi,hcop,hM,hf0,hfM,hfv⟩:=hJ q hq
    obtain ⟨hd,he⟩:=mixed_pair_digit_value M p j (s*q) (f q) hp (Nat.mul_pos hs hpq.pos) (hsc.mul_left hcop) hM ⟨hf0,hfM⟩ hfv hj.2
    refine ⟨hd,?_⟩
    change (↑(w q/(b:ℤ)):ZMod p)=u*(q:ZMod p)⁻¹
    rw [he]
    simp only [u,Nat.cast_mul,mul_inv_rev]
    ring
  refine ⟨fun q hq=>(hdigit q hq).1,?_⟩
  intro t
  obtain ⟨F,hF,ht⟩:=protected_prime_target_coverage p W R J hW hwp
    (fun q hq=>⟨(hJ q hq).1,(hJ q hq).2.1,(hJ q hq).2.2.1,(hJ q hq).2.2.2.1⟩) hR hN hN2 hN3 (u⁻¹*t)
  refine ⟨F,hF,?_⟩
  calc
    _=∑ q∈F,u*(q:ZMod p)⁻¹:=Finset.sum_congr rfl (fun q hq=>(hdigit q (hF hq)).2)
    _=u*(∑ q∈F,(q:ZMod p)⁻¹):=by rw [Finset.mul_sum]
    _=t:=by rw [ht,←mul_assoc,mul_inv_cancel₀ hu,one_mul]
#print axioms mixed_prime_column_pair_coverage
end Erdos287
