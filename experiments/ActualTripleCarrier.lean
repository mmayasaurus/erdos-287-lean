import TriplePartnerBudget
import MaximalLayerDifference
open Classical
open scoped BigOperators
namespace Erdos287
/-- Exact grid membership forces divisibility of the three-carrier
cleared numerator, even for proper maximal prime powers. -/
theorem actual_three_carrier_numerator (S:Finset ℕ) (pos:ℕ→Bool)
    (p e a b c K:ℕ) (hp:p.Prime) (he:0<e)
    (ha:0<a∧a<p) (hb:0<b∧b<p) (hc:0<c∧c<p)
    (hab:a≠b) (hac:a≠c) (hbc:b≠c)
    (h1:p^e*a∈S) (h2:p^e*b∈S) (h3:p^e*c∈S)
    (hS:∀ n∈S,0<n)
    (hother:∀ n∈S,n≠p^e*a→n≠p^e*b→n≠p^e*c→¬p^e∣n)
    (hK:¬p^e∣K) (hg:(signedGridMass S pos).den∣K):
    (p:ℤ)∣ changeSign (pos (p^e*a))*(b:ℤ)*c+
      changeSign (pos (p^e*b))*(a:ℤ)*c+changeSign (pos (p^e*c))*(a:ℤ)*b:=by
  let u:=p^e*a
  let v:=p^e*b
  let w:=p^e*c
  have hpow:0<p^e:=pow_pos hp.pos _
  have huv:u≠v:=fun h=>hab (Nat.eq_of_mul_eq_mul_left hpow h)
  have huw:u≠w:=fun h=>hac (Nat.eq_of_mul_eq_mul_left hpow h)
  have hvw:v≠w:=fun h=>hbc (Nat.eq_of_mul_eq_mul_left hpow h)
  let T:Finset ℕ:=((S.erase u).erase v).erase w
  have hu:u∈S:=h1
  have hv:v∈S.erase u:=Finset.mem_erase.mpr ⟨huv.symm,h2⟩
  have hw:w∈(S.erase u).erase v:=Finset.mem_erase.mpr ⟨hvw.symm,Finset.mem_erase.mpr ⟨huw.symm,h3⟩⟩
  have hT:∀ n∈T,0<n:=fun n hn=>hS n (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hn)))
  let x:=signedGridMass T pos
  have hx:¬p^e∣x.den:=by
    intro h
    obtain ⟨n,hn,hdn⟩:=prime_power_lcm_carrier T p e hp he hT (h.trans (signed_mass_den_dvd T pos hT))
    exact hother n (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hn)))
      (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hn)))
      (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hn)) (Finset.ne_of_mem_erase hn) hdn
  let N:ℤ:=changeSign (pos u)*(b:ℤ)*c+changeSign (pos v)*(a:ℤ)*c+changeSign (pos w)*(a:ℤ)*b
  let C:ℕ:=p^e*a*b*c
  have hC:0<C:=Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hpow ha.1) hb.1) hc.1
  have hsub:signedGridMass S pos-x=(N:ℚ)/C:=by
    have hsu:=Finset.sum_erase_add S (fun n:ℕ=>if pos n then (1:ℚ)/n else -(1:ℚ)/n) hu
    have hsv:=Finset.sum_erase_add (S.erase u) (fun n:ℕ=>if pos n then (1:ℚ)/n else -(1:ℚ)/n) hv
    have hsw:=Finset.sum_erase_add ((S.erase u).erase v) (fun n:ℕ=>if pos n then (1:ℚ)/n else -(1:ℚ)/n) hw
    change (∑ n∈S,if pos n then (1:ℚ)/n else -(1:ℚ)/n)-(∑ n∈T,if pos n then (1:ℚ)/n else -(1:ℚ)/n)=_
    rw [←hsu,←hsv,←hsw]
    have hterm:(if pos u then (1:ℚ)/u else -(1:ℚ)/u)+(if pos v then (1:ℚ)/v else -(1:ℚ)/v)+(if pos w then (1:ℚ)/w else -(1:ℚ)/w)=(N:ℚ)/C:=by
      dsimp [N,C]
      cases hpu:pos u <;> cases hpv:pos v <;> cases hpw:pos w <;> simp [changeSign,hpu,hpv,hpw,u,v,w]
      all_goals push_cast; field_simp [show (a:ℚ)≠0 by exact_mod_cast ha.1.ne',show (b:ℚ)≠0 by exact_mod_cast hb.1.ne',show (c:ℚ)≠0 by exact_mod_cast hc.1.ne',show (p:ℚ)≠0 by exact_mod_cast hp.ne_zero] <;> ring
    linarith
  have hn:(p:ℤ)∣N:=by
    by_contra h
    have hdiv:p^e∣C:=by dsimp [C];exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
    have hsurv:=prime_layer_survives N C p e hC hp hdiv h
    have hden:=Rat.sub_den_dvd_lcm (signedGridMass S pos) x
    rw [hsub] at hden
    have hh:=hsurv.trans hden
    have hf: e≤(Nat.lcm (signedGridMass S pos).den x.den).factorization p:=
      (hp.pow_dvd_iff_le_factorization (Nat.lcm_ne_zero (signedGridMass S pos).den_nz x.den_nz)).mp hh
    rw [Nat.factorization_lcm (signedGridMass S pos).den_nz x.den_nz] at hf
    change e≤max ((signedGridMass S pos).den.factorization p) (x.den.factorization p) at hf
    rcases le_max_iff.mp hf with h|h
    · exact hK (((hp.pow_dvd_iff_le_factorization (signedGridMass S pos).den_nz).mpr h).trans hg)
    · exact hx ((hp.pow_dvd_iff_le_factorization x.den_nz).mpr h)
  exact hn
#print axioms actual_three_carrier_numerator
end Erdos287
