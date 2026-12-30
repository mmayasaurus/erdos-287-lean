import CompactMultiDigitTrim
import CompactCofactorActualLift
open scoped BigOperators
namespace Erdos287.FreeLayerLift
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- Skip a prescribed initial band of digits. The remaining cofactor
menus repair the full modulus provided the incoming target already
satisfies those trimmed digits. -/
theorem trimmed_cofactor_lift (D p e r:ℕ) (hp:p.Prime) (hD:0<D)
    (hv:D.factorization p=e) (hr:r≤e)
    (U:ℕ→Finset ℕ) (k:ℕ→ℕ→ℕ) (N:ℤ) (hN:(p:ℤ)^r∣N)
    (hU:∀ i<e-r,∀ d∈U i,0<d∧d∣D∧d=p^(e-r-i)*k i d∧(k i d:ZMod p)≠0)
    (hmenu:∀ i<e-r,∀ x:ZMod p,∃ T⊆U i,(∑ d∈T,(k i d:ZMod p)⁻¹)=x):
    ∃ T⊆(Finset.range (e-r)).biUnion U,(p:ℤ)^e∣N+∑ d∈T,((D/d:ℕ):ℤ) := by
  have hpd:p^r∣D:=(hp.pow_dvd_iff_le_factorization hD.ne').mpr (by omega)
  let D':=D/p^r
  have hpw:0<p^r:=pow_pos hp.pos _
  have hD':0<D':=Nat.div_pos (Nat.le_of_dvd hD hpd) hpw
  have hD'val:D'.factorization p=e-r:=by
    dsimp [D'];rw [Nat.factorization_div hpd,Finsupp.tsub_apply,hv,Nat.factorization_pow_self hp]
  obtain ⟨n,hn⟩:=hN
  have hU':∀ i<e-r,∀ d∈U i,0<d∧d∣D'∧d=p^(e-r-i)*k i d∧(k i d:ZMod p)≠0:=by
    intro i hi d hd
    obtain ⟨hd0,hdiv,hde,hkn⟩:=hU i hi d hd
    have hk0:0<k i d:=by
      by_contra! h
      have he:k i d=0:=by omega
      simp [he] at hkn
    have hnd:¬p∣k i d:=fun h=>hkn ((ZMod.natCast_eq_zero_iff _ _).mpr h)
    have hvalk:(k i d).factorization p=0:=Nat.factorization_eq_zero_of_not_dvd hnd
    have hdv:d.factorization p=e-r-i:=by
      rw [hde,Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hk0.ne',Finsupp.add_apply,Nat.factorization_pow_self hp,hvalk,add_zero]
    have hqv:(D/d).factorization p=e-(e-r-i):=by rw [Nat.factorization_div hdiv,Finsupp.tsub_apply,hv,hdv]
    have hq0:0<D/d:=Nat.div_pos (Nat.le_of_dvd hD hdiv) hd0
    have hpquot:p^r∣D/d:=(hp.pow_dvd_iff_le_factorization hq0.ne').mpr (by omega)
    obtain ⟨v,hv'⟩:=hpquot
    have hDprod:D=d*(p^r*v):=by rw [←hv',Nat.mul_div_cancel' hdiv]
    have hDprod':D'=d*v:=by dsimp [D'];rw [hDprod,show d*(p^r*v)=p^r*(d*v) by ring,Nat.mul_div_cancel_left _ hpw]
    exact ⟨hd0,⟨v,hDprod'⟩,hde,hkn⟩
  obtain ⟨T,hT,ht⟩:=complete_cofactor_lift D' p (e-r) hp hD' hD'val U k n hU' hmenu
  refine ⟨T,hT,?_⟩
  have hweights:∀ d∈T,D/d=p^r*(D'/d):=by
    intro d hd
    obtain ⟨i,hi,hdi⟩:=Finset.mem_biUnion.mp (hT hd)
    obtain ⟨hd0,hdiv,_,_⟩:=hU' i (Finset.mem_range.mp hi) d hdi
    have he:D=p^r*D':=(Nat.mul_div_cancel' hpd).symm
    rw [he,←Nat.mul_div_cancel' hdiv,show p^r*(d*(D'/d))=d*(p^r*(D'/d)) by ring,Nat.mul_div_cancel_left _ hd0]
    rw [Nat.mul_div_cancel' hdiv]
  have hs:∑ d∈T,((D/d:ℕ):ℤ)=(p:ℤ)^r*∑ d∈T,((D'/d:ℕ):ℤ):=by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun d hd=>by exact_mod_cast hweights d hd)
  rw [hn,hs,←mul_add,←show r+(e-r)=e by omega,pow_add]
  exact mul_dvd_mul_left _ ht
#print axioms trimmed_cofactor_lift
end Erdos287.FreeLayerLift
