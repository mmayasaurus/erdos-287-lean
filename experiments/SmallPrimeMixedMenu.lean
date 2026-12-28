import MixedPairDigit
import MixedColumnActualPairMenu
open scoped BigOperators
namespace Erdos287
/-- Mixed-layer pairs have nonzero weights at every prime,
so p-1 protected pairs suffice even at p=2. This is the small-prime
alternative to the inverse-prime Fourier threshold. -/
theorem mixed_column_linear_menu (M p j s:ℕ) (hp:p.Prime)
    (hs:0<s)(hsc:s.Coprime p)(hj:0<j∧j≤Nat.log p M)
    (J:Finset ℕ) (f:ℕ→ℕ)
    (hJ:∀ q∈J,0<q∧q.Coprime p∧p^j*(s*q)≤M∧
      0<f q∧f q≤M∧(f q).factorization p<j)
    (hN:p≤J.card+1):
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
  have hd:∀ v∈E,(b:ℤ)∣w v∧(↑(w v/(b:ℤ)):ZMod p)≠0:=by
    intro v hv
    obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hv
    obtain ⟨hq0,hcop,hM,hf0,hfM,hfv⟩:=hJ q hq
    exact mixed_pair_digit M p j (s*q) (f q) hp (mul_pos hs hq0) (hsc.mul_left hcop) hM ⟨hf0,hfM⟩ hfv hj.2
  refine ⟨fun v hv=>(hd v hv).1,?_⟩
  apply finite_prime_pair_coverage p hp E (fun v=>↑(w v/(b:ℤ))) (fun v hv=>(hd v hv).2)
  simpa [E,Finset.card_image_of_injective _ hg] using hN
#print axioms mixed_column_linear_menu
end Erdos287
