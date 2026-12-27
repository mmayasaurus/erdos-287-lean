import ActualTripleExact
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
open Classical
open scoped BigOperators
namespace Erdos287

/-- Arbitrary finite maximal-layer cofactor support: the signed
cleared numerator is divisible by p whenever the full signed
difference lives on a grid missing this prime power. -/
theorem actual_signed_row_numerator (S J:Finset ℕ) (pos:ℕ→Bool)
    (p e C K:ℕ) (hp:p.Prime) (he:0<e) (hC:0<C)
    (hJ:∀ j∈J,0<j∧j∣C)
    (hRow:∀ n∈S,p^e∣n↔∃ j∈J,n=p^e*j)
    (hsub:J.image (fun j=>p^e*j)⊆S)
    (hS:∀ n∈S,0<n)
    (hK:¬p^e∣K) (hg:(signedGridMass S pos).den∣K):
    (p:ℤ)∣∑ j∈J,changeSign (pos (p^e*j))*(C/j:ℕ):=by
  classical
  let U:=J.image (fun j=>p^e*j)
  let T:=S\U
  let N:ℤ:=∑ j∈J,changeSign (pos (p^e*j))*(C/j:ℕ)
  let x:=signedGridMass T pos
  have hpow:0<p^e:=pow_pos hp.pos _
  have hT:∀ n∈T,0<n:=fun n hn=>hS n (Finset.mem_sdiff.mp hn).1
  have hx:¬p^e∣x.den:=by
    intro h
    obtain ⟨n,hn,hd⟩:=prime_power_lcm_carrier T p e hp he hT (h.trans (signed_mass_den_dvd T pos hT))
    obtain ⟨j,hj,heq⟩:=(hRow n (Finset.mem_sdiff.mp hn).1).mp hd
    exact (Finset.mem_sdiff.mp hn).2 (Finset.mem_image.mpr ⟨j,hj,heq.symm⟩)
  have hU:U⊆S:=hsub
  have heq:signedGridMass S pos-x=signedGridMass U pos:=by
    have h:=Finset.sum_sdiff (f:=fun n:ℕ=>if pos n then (1:ℚ)/n else -(1:ℚ)/n) hU
    change signedGridMass T pos+signedGridMass U pos=signedGridMass S pos at h
    change signedGridMass S pos-signedGridMass T pos=_
    linarith
  have hrow:signedGridMass U pos=(N:ℚ)/(p^e*C:ℕ):=by
    unfold signedGridMass N
    dsimp [U]
    rw [Finset.sum_image (show Set.InjOn (fun j:ℕ=>p^e*j) ↑J from fun a ha b hb h=>Nat.eq_of_mul_eq_mul_left hpow h)]
    rw [Int.cast_sum,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j hj
    obtain ⟨hj0,hjd⟩:=hJ j hj
    have hdiv:((C/j:ℕ):ℚ)*j=C:=by exact_mod_cast Nat.div_mul_cancel hjd
    have hdiv2:((C:ℤ)/j:ℤ)*(j:ℤ)=C:=by exact_mod_cast Nat.div_mul_cancel hjd
    have hdiv3:(((C:ℤ)/(j:ℤ):ℤ):ℚ)*(j:ℚ)=C:=by exact_mod_cast hdiv2
    have hq0:(j:ℚ)≠0:=by exact_mod_cast hj0.ne'
    have hC0:(C:ℚ)≠0:=by exact_mod_cast hC.ne'
    have hp0:(p:ℚ)≠0:=by exact_mod_cast hp.ne_zero
    cases hpos:pos (p^e*j) <;> simp [changeSign,hpos] <;> push_cast <;> field_simp <;> nlinarith
  have hsub':signedGridMass S pos-x=(N:ℚ)/(p^e*C:ℕ):=heq.trans hrow
  have hden:=Rat.sub_den_dvd_lcm (signedGridMass S pos) x
  rw [hsub'] at hden
  by_contra hn
  have hsurv:=prime_layer_survives N (p^e*C) p e (Nat.mul_pos hpow hC) hp (dvd_mul_right _ _) hn
  have hh:=hsurv.trans hden
  have hf:e≤(Nat.lcm (signedGridMass S pos).den x.den).factorization p:=
    (hp.pow_dvd_iff_le_factorization (Nat.lcm_ne_zero (signedGridMass S pos).den_nz x.den_nz)).mp hh
  rw [Nat.factorization_lcm (signedGridMass S pos).den_nz x.den_nz] at hf
  change e≤max ((signedGridMass S pos).den.factorization p) (x.den.factorization p) at hf
  rcases le_max_iff.mp hf with h|h
  · exact hK (((hp.pow_dvd_iff_le_factorization (signedGridMass S pos).den_nz).mpr h).trans hg)
  · exact hx ((hp.pow_dvd_iff_le_factorization x.den_nz).mpr h)
#print axioms actual_signed_row_numerator
end Erdos287
