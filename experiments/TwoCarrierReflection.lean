import CrossBlockGrid
import MaximalLayerDifference
open Classical
open scoped BigOperators
namespace Erdos287

def changeSign (b:Bool):ℤ := if b then 1 else -1

/-- Two distinct cofactors below p can cancel at a maximal row
only with equal signed changes and complementary cofactors. -/
theorem two_carrier_reflection (p c d:ℕ) (s t:Bool)
    (hc:0<c∧c<p) (hd:0<d∧d<p) (hne:c≠d)
    (h:(p:ℤ)∣changeSign s*(d:ℤ)+changeSign t*(c:ℤ)):
    s=t∧c+d=p:=by
  have hp:(0:ℤ)<p:=by exact_mod_cast (hc.1.trans hc.2)
  have hc':(0:ℤ)<c:=by exact_mod_cast hc.1
  have hd':(0:ℤ)<d:=by exact_mod_cast hd.1
  have hcp:(c:ℤ)<p:=by exact_mod_cast hc.2
  have hdp:(d:ℤ)<p:=by exact_mod_cast hd.2
  have hne':(c:ℤ)≠d:=by exact_mod_cast hne
  obtain ⟨k,hk⟩:=h
  cases s <;> cases t <;> simp [changeSign] at hk ⊢
  · have h1:k≤-1:=by
      by_contra! h
      nlinarith
    have h2:-1≤k:=by
      by_contra! h
      nlinarith
    have he:k= -1:=by omega
    rw [he] at hk
    omega
  · have h1:k=0:=by
      by_contra h
      rcases lt_or_gt_of_ne h with h|h <;> nlinarith
    rw [h1] at hk
    omega
  · have h1:k=0:=by
      by_contra h
      rcases lt_or_gt_of_ne h with h|h <;> nlinarith
    rw [h1] at hk
    omega
  · have h1:1≤k:=by
      by_contra! h
      nlinarith
    have h2:k≤1:=by
      by_contra! h
      nlinarith
    have he:k=1:=by omega
    rw [he] at hk
    omega

/-- The signed two-carrier result follows from actual rational
grid membership and lower valuations in the remaining sites. -/
theorem actual_two_carrier_reflection (S:Finset ℕ) (pos:ℕ→Bool)
    (p e c d K:ℕ) (hp:p.Prime) (he:0<e)
    (hc:0<c∧c<p) (hd:0<d∧d<p) (hcd:c≠d)
    (h1:p^e*c∈S) (h2:p^e*d∈S)
    (hS:∀ n∈S,0<n)
    (hother:∀ n∈S,n≠p^e*c→n≠p^e*d→¬p^e∣n)
    (hK:¬p^e∣K) (hg:(signedGridMass S pos).den∣K):
    pos (p^e*c)=pos (p^e*d)∧c+d=p:=by
  let u:=p^e*c
  let v:=p^e*d
  have hpow:0<p^e:=pow_pos hp.pos _
  have huv:u≠v:=fun h=>hcd (Nat.eq_of_mul_eq_mul_left hpow h)
  let T:Finset ℕ:=(S.erase u).erase v
  have hu:u∈S:=h1
  have hv:v∈S.erase u:=Finset.mem_erase.mpr ⟨huv.symm,h2⟩
  have hT:∀ n∈T,0<n:=fun n hn=>hS n (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hn))
  let x:=signedGridMass T pos
  have hx:¬p^e∣x.den:=by
    intro h
    obtain ⟨n,hn,hdn⟩:=prime_power_lcm_carrier T p e hp he hT (h.trans (signed_mass_den_dvd T pos hT))
    exact hother n (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hn))
      (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hn)) (Finset.ne_of_mem_erase hn) hdn
  let N:ℤ:=changeSign (pos u)*(d:ℤ)+changeSign (pos v)*(c:ℤ)
  let C:ℕ:=p^e*c*d
  have hC:0<C:=Nat.mul_pos (Nat.mul_pos hpow hc.1) hd.1
  have hsub:signedGridMass S pos-x=(N:ℚ)/C:=by
    have hsu:=Finset.sum_erase_add S (fun n:ℕ=>if pos n then (1:ℚ)/n else -(1:ℚ)/n) hu
    have hsv:=Finset.sum_erase_add (S.erase u) (fun n:ℕ=>if pos n then (1:ℚ)/n else -(1:ℚ)/n) hv
    change (∑ n∈S,if pos n then (1:ℚ)/n else -(1:ℚ)/n)-(∑ n∈T,if pos n then (1:ℚ)/n else -(1:ℚ)/n)=_
    rw [←hsu,←hsv]
    have hterm:(if pos u then (1:ℚ)/u else -(1:ℚ)/u)+(if pos v then (1:ℚ)/v else -(1:ℚ)/v)=(N:ℚ)/C:=by
      dsimp [N,C]
      cases hpu:pos u <;> cases hpv:pos v <;> simp [changeSign,hpu,hpv,u,v]
      all_goals push_cast; field_simp [show (c:ℚ)≠0 by exact_mod_cast hc.1.ne',show (d:ℚ)≠0 by exact_mod_cast hd.1.ne',show (p:ℚ)≠0 by exact_mod_cast hp.ne_zero] <;> ring
    linarith
  have hn:(p:ℤ)∣N:=by
    by_contra h
    have hdiv:p^e∣C:=by dsimp [C];exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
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
  exact two_carrier_reflection p c d (pos u) (pos v) hc hd hcd hn
#print axioms two_carrier_reflection
#print axioms actual_two_carrier_reflection
end Erdos287
