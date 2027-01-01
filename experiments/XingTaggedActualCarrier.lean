import XingTaggedQfreeSupply
import XingCarrierTarget
import XingOddLCMExact
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 500000

/-- Embed the tagged cofactor pool in an actual odd-LCM row. Its
neighbors cannot be short ordinary-prime carriers with primes
coprime to the tags. Adequate cofactor width and the factor cutoff
are explicit, rather than an assumed surviving arbitrary-deletion pool. -/
theorem xing_tagged_actual_carrier (m p e Y L R x z H K:ℕ)
    (hm:0<m) (hmo:Odd m) (hp:p.Prime) (hp3:3≤p) (hme:m.factorization p≤e)
    (hpe:p^e≤Y) (hY:0<Y)
    (hmf:∀ q:ℕ,q.Prime→q≠p→q∣m→m.factorization q≤1∧q^2≤Y)
    (hL:K<L) (hR:K<R) (hLo:Odd L) (hRo:Odd R) (hLR:L.Coprime R)
    (hAL:(m*p^(e-m.factorization p)).Coprime L)
    (hAR:(m*p^(e-m.factorization p)).Coprime R)
    (hx:0<x) (hwidth:x+2*(L*R)*(H+1)≤z) (hz:z^2≤Y):
    ∃ S:Finset ℕ,(5:ℝ)*H/12≤(S.card:ℝ)+z.sqrt+1 ∧
      ∀ n∈S,0<n∧m∣n∧p^e∣n∧m*p^(e-m.factorization p)*x≤n∧
        n≤m*p^(e-m.factorization p)*z∧n∣xingOddLCM Y ∧
        ∀ q j:ℕ,0<j→j≤K→q.Coprime L→q.Coprime R→n-1≠j*q∧n+1≠j*q := by
  let a:=m*p^(e-m.factorization p)
  have ha:0<a:=mul_pos hm (pow_pos hp.pos _)
  obtain ⟨C,hcount,hC⟩:=xing_tagged_qfree_cofactor_supply a L R x z H K p hp hp3 ha hL hR hLo hRo hLR hAL hAR hx hwidth
  let S:=C.image (fun d=>a*d)
  have hcard:S.card=C.card:=Finset.card_image_of_injective _ (fun i j hij=>Nat.eq_of_mul_eq_mul_left ha hij)
  refine ⟨S,by rw [hcard];exact hcount,?_⟩
  intro n hn
  obtain ⟨d,hd,rfl⟩:=Finset.mem_image.mp hn
  obtain ⟨hdx,hdz,hdo,hds,hdq,hdcop,hl,hr,hsafe⟩:=hC d hd
  have hd0:0<d:=hx.trans_le hdx
  have hdf:∀ q:ℕ,q.Prime→q≠p→q∣d→d.factorization q≤1∧q^2≤Y:=by
    intro q hq hqp hqd
    refine ⟨?_,(Nat.pow_le_pow_left ((Nat.le_of_dvd hd0 hqd).trans hdz) 2).trans hz⟩
    by_contra! h
    have hh: q^2∣d:=(hq.pow_dvd_iff_le_factorization hd0.ne').mpr (by omega)
    exact (Nat.squarefree_iff_prime_squarefree.mp hds q hq) (by simpa [pow_two] using hh)
  have hpow:=xing_target_carrier_exponent m d p e hm hd0 hp hme hdq
  have hbounded:=xing_target_carrier m d p e Y hm hd0 hp hme hdq hmf hdf hpe hY
  have he:a*d=m*d*p^(e-m.factorization p):=by dsimp [a];ring
  have hpo:Odd p:=by
    rcases hp.eq_two_or_odd with h|h
    · omega
    · exact Nat.odd_iff.mpr h
  have hno:Odd (a*d):=(hmo.mul hpo.pow).mul hdo
  have h0:0<a*d:=mul_pos ha hd0
  have hdvd:p^e∣a*d:=by
    apply (hp.pow_dvd_iff_le_factorization h0.ne').mpr
    rw [he,hpow]
  have hgrid:a*d∣xingOddLCM Y:=by
    apply xing_odd_lcm_divisible Y _ h0 (Nat.odd_iff.mp hno)
    rw [he];exact hbounded
  exact ⟨h0,⟨p^(e-m.factorization p)*d,by simp [a,mul_assoc]⟩,hdvd,
    Nat.mul_le_mul_left _ hdx,Nat.mul_le_mul_left _ hdz,hgrid,hsafe⟩

#print axioms xing_tagged_actual_carrier
end Erdos287
