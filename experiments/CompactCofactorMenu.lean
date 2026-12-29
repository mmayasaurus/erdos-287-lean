import CompactActualMenuLayers
open scoped BigOperators
namespace Erdos287.FreeLayerLift
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- The normalized cleared weight of a denominator p^(e-i)*k
is a common unit times the inverse of its p-free cofactor.
The common unit cancels from the question of full residue coverage. -/
theorem cofactor_weight (D p e i d k:ℕ) (hp:p.Prime) (hD:0<D)
    (hv:D.factorization p=e) (hi:i≤e) (hd:0<d) (hdiv:d∣D)
    (he:d=p^(e-i)*k) (hk:(k:ZMod p)≠0) :
    ((((D/d:ℕ):ℤ)/(p:ℤ)^i):ZMod p)=((D/p^e:ℕ):ZMod p)*(k:ZMod p)⁻¹ := by
  haveI : Fact p.Prime:=⟨hp⟩
  have hval: d.factorization p=e-i:=by
    have hk0:0<k:=by
      by_contra h
      have hz:k=0:=by omega
      simp [hz] at hk
    have hkn:¬p∣k:=fun h=>hk ((ZMod.natCast_eq_zero_iff _ _).mpr h)
    have hf:k.factorization p=0:=Nat.factorization_eq_zero_of_not_dvd hkn
    rw [he,Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hk0.ne',Finsupp.add_apply,
      Nat.factorization_pow_self hp,hf,add_zero]
  have hv':(D/d).factorization p=i:=by
    rw [Nat.factorization_div hdiv,Finsupp.tsub_apply,hv,hval]
    omega
  have hpow:p^i∣D/d:=(hp.pow_dvd_iff_le_factorization (Nat.div_pos (Nat.le_of_dvd hD hdiv) hd).ne').mpr (by omega)
  obtain ⟨u,hu⟩:=hpow
  have hpf:p^e∣D:=(hp.pow_dvd_iff_le_factorization hD.ne').mpr (by omega)
  have hDprod:D=d*(D/d):=(Nat.mul_div_cancel' hdiv).symm
  have hprod:D=p^e*(k*u):=by
    rw [hDprod,hu,he]
    have hpow':p^(e-i)*p^i=p^e:=by rw [←pow_add];congr 1;omega
    calc
      p^(e-i)*k*(p^i*u)=p^(e-i)*p^i*(k*u):=by ring
      _=p^e*(k*u):=by rw [hpow']
  have hquot:D/p^e=k*u:=by rw [hprod,Nat.mul_div_cancel_left _ (pow_pos hp.pos _)]
  have hquot':((D/d:ℕ):ℤ)/(p:ℤ)^i=(u:ℤ):=by
    have hc:((D/d:ℕ):ℤ)=(p:ℤ)^i*(u:ℤ):=by exact_mod_cast hu
    rw [hc,Int.mul_ediv_cancel_left _ (pow_ne_zero _ (by exact_mod_cast hp.ne_zero))]
  rw [hquot',hquot]
  push_cast
  field_simp <;> ring

theorem cofactor_unit (D p e:ℕ) (hp:p.Prime) (hD:0<D) (hv:D.factorization p=e) :
    ((D/p^e:ℕ):ZMod p)≠0 := by
  have hpow:p^e∣D:=(hp.pow_dvd_iff_le_factorization hD.ne').mpr (by omega)
  intro hz
  have hq:p∣D/p^e:=(ZMod.natCast_eq_zero_iff _ _).mp hz
  have he:D=p^e*(D/p^e):=(Nat.mul_div_cancel' hpow).symm
  obtain ⟨k,hk⟩:=hq
  have hh:p^(e+1)∣D:=by
    refine ⟨k,?_⟩
    conv_lhs=>rw [he,hk]
    rw [pow_succ]
    ring
  have hle: e+1≤D.factorization p:=(hp.pow_dvd_iff_le_factorization hD.ne').mp hh
  omega

theorem cofactor_menu_transfer (D p e i:ℕ) (hp:p.Prime) (hD:0<D)
    (hv:D.factorization p=e) (hi:i≤e)
    (R:Finset ℕ) (k:ℕ→ℕ)
    (hR:∀ d∈R,0<d∧d∣D∧d=p^(e-i)*k d∧(k d:ZMod p)≠0)
    (hmenu:∀ r:ZMod p,∃ T⊆R,(∑ d∈T,(k d:ZMod p)⁻¹)=r):
    ∀ r:ZMod p,∃ T⊆R,(∑ d∈T,((((D/d:ℕ):ℤ)/(p:ℤ)^i):ZMod p))=r := by
  haveI : Fact p.Prime:=⟨hp⟩
  let C:=((D/p^e:ℕ):ZMod p)
  have hC:C≠0:=cofactor_unit D p e hp hD hv
  intro r
  obtain ⟨T,hT,hr⟩:=hmenu (r/C)
  refine ⟨T,hT,?_⟩
  have hsum:∑ d∈T,Int.cast (R:=ZMod p) (((D/d:ℕ):ℤ)/(p:ℤ)^i)=C*∑ d∈T,(k d:ZMod p)⁻¹:=by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d hd
    obtain ⟨hd0,hdiv,he,hk⟩:=hR d (hT hd)
    exact cofactor_weight D p e i d (k d) hp hD hv hi hd0 hdiv he hk
  rw [hsum,hr]
  field_simp <;> ring
#print axioms cofactor_weight
#print axioms cofactor_menu_transfer
end Erdos287.FreeLayerLift
