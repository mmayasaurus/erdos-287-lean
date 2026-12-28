import ProtectedDigitTransfer
import Mathlib.NumberTheory.Chebyshev
open scoped BigOperators
namespace Erdos287
/-- Complement valuation for a cleared reciprocal. -/
theorem protected_lcm_weight_val (M p d:ℕ) (hp:p.Prime) (hd:0<d∧d≤M):
    (Nat.lcmUpto M/d).factorization p+d.factorization p=Nat.log p M := by
  have hD:d∣Nat.lcmUpto M:=Finset.dvd_lcm (Finset.mem_Icc.mpr hd)
  have hw:0<Nat.lcmUpto M/d:=Nat.div_pos (Nat.le_of_dvd (Nat.lcmUpto_pos M) hD) hd.1
  have h:=congrArg (fun x:ℕ=>x.factorization p) (Nat.div_mul_cancel hD)
  rwa [Nat.factorization_mul hw.ne' hd.1.ne',Finsupp.add_apply,Nat.factorization_lcmUpto M hp] at h

theorem protected_lcm_weight_dvd (M p d j:ℕ) (hp:p.Prime) (hd:0<d∧d≤M)
    (hval:d.factorization p≤j):
    p^(Nat.log p M-j)∣Nat.lcmUpto M/d := by
  have hD:d∣Nat.lcmUpto M:=Finset.dvd_lcm (Finset.mem_Icc.mpr hd)
  have hw:0<Nat.lcmUpto M/d:=Nat.div_pos (Nat.le_of_dvd (Nat.lcmUpto_pos M) hD) hd.1
  have hv:=protected_lcm_weight_val M p d hp hd
  exact (hp.pow_dvd_iff_le_factorization hw.ne').mpr (by omega)

theorem protected_lcm_normalized_digit (M p j c:ℕ) (hp:p.Prime) (hc:0<c)
    (hcop:c.Coprime p) (hM:p^j*c≤M) (hj:j≤Nat.log p M) :
    p^(Nat.log p M-j)∣Nat.lcmUpto M/(p^j*c) ∧
    (((Nat.lcmUpto M/(p^j*c))/p^(Nat.log p M-j):ℕ):ZMod p)=
      ((Nat.lcmUpto M/p^Nat.log p M:ℕ):ZMod p)*(c:ZMod p)⁻¹ := by
  letI : Fact p.Prime:=⟨hp⟩
  let D:=Nat.lcmUpto M
  let e:=Nat.log p M
  have hD:p^e∣D:=(hp.pow_dvd_iff_le_factorization (Nat.lcmUpto_ne_zero M)).mpr (by dsimp [D,e];rw [Nat.factorization_lcmUpto M hp])
  have hnd:p^j*c∣D:=Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨Nat.mul_pos (pow_pos hp.pos _) hc,hM⟩)
  let W:=D/(p^j*c)
  have hW:W*(p^j*c)=D:=Nat.div_mul_cancel hnd
  have hdiv:p^e∣W*(p^j*c):=by rwa [hW]
  have hfactor:p^e=p^(e-j)*p^j:=by rw [←pow_add]; congr; omega
  have hcancel:p^(e-j)∣W*c := by
    rw [hfactor,show W*(p^j*c)=p^j*(W*c) by ring,Nat.mul_comm (p^(e-j))] at hdiv
    exact (Nat.mul_dvd_mul_iff_left (pow_pos hp.pos _)).mp hdiv
  have hw:p^(e-j)∣W := (hcop.symm.pow_left _).dvd_of_dvd_mul_right hcancel
  refine ⟨hw,?_⟩
  have he:W/p^(e-j)*c=D/p^e := by
    apply Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos e)
    calc
      _ = (W/p^(e-j)*p^(e-j))*(p^j*c) := by rw [hfactor]; ring
      _ = D := by rw [Nat.div_mul_cancel hw,hW]
      _ = _ := (Nat.div_mul_cancel hD).symm
  have he' : ((W/p^(e-j):ℕ):ZMod p)*(c:ZMod p)=((D/p^e:ℕ):ZMod p) := by rw [←Nat.cast_mul,he]
  have hunit:(c:ZMod p)≠0 := by
    intro hz
    have hh:=ZMod.coe_mul_inv_eq_one c hcop
    rw [hz,zero_mul] at hh
    exact zero_ne_one hh
  exact (eq_mul_inv_iff_mul_eq₀ hunit).2 he'

theorem protected_lcm_unit (M p:ℕ) (hp:p.Prime):
    ((Nat.lcmUpto M/p^Nat.log p M:ℕ):ZMod p)≠0 := by
  have he:(Nat.lcmUpto M).factorization p=Nat.log p M:=Nat.factorization_lcmUpto M hp
  have hd:p^Nat.log p M∣Nat.lcmUpto M:=(hp.pow_dvd_iff_le_factorization (Nat.lcmUpto_ne_zero M)).2 (by rw [he])
  intro hz
  have hpdiv := (ZMod.natCast_eq_zero_iff _ _).mp hz
  have hmore:p^(Nat.log p M+1)∣Nat.lcmUpto M := by
    rw [pow_succ,Nat.mul_comm]
    have hh:=Nat.mul_dvd_mul_right hpdiv (p^Nat.log p M)
    rwa [Nat.div_mul_cancel hd] at hh
  have h := (hp.pow_dvd_iff_le_factorization (Nat.lcmUpto_ne_zero M)).mp hmore
  omega

theorem protected_actual_digit_pool (M p j:ℕ) (hp:p.Prime) (hj:0<j)
    (hje:j≤Nat.log p M) (J:Finset ℕ) (c:ℕ→ℕ)
    (hC:∀ q∈J,0<c q∧(c q).Coprime p∧p^j*c q≤M)
    (h:∀ t:ZMod (p^j),∃ S⊆J,(∑ q∈S,(c q:ZMod (p^j))⁻¹)=t):
    ∀ t:ZMod p,∃ S⊆J,
      (∑ q∈S,(((Nat.lcmUpto M/(p^j*c q))/p^(Nat.log p M-j):ℕ):ZMod p))=t := by
  letI : Fact p.Prime:=⟨hp⟩
  intro t
  let u:=((Nat.lcmUpto M/p^Nat.log p M:ℕ):ZMod p)
  have hu:u≠0:=protected_lcm_unit M p hp
  obtain ⟨S,hS,hs⟩:=protected_full_prime_digit p j hp hj J c (fun q hq=>(hC q hq).2.1) h
    (u⁻¹*t)
  refine ⟨S,hS,?_⟩
  calc
    _=∑ q∈S,u*(c q:ZMod p)⁻¹:=by
      apply Finset.sum_congr rfl
      intro q hq
      obtain ⟨h0,hcop,hM⟩:=hC q (hS hq)
      exact (protected_lcm_normalized_digit M p j (c q) hp h0 hcop hM hje).2
    _=u*(∑ q∈S,(c q:ZMod p)⁻¹):=by rw [Finset.mul_sum]
    _=t:=by rw [hs,←mul_assoc,mul_inv_cancel₀ hu,one_mul]

#print axioms protected_lcm_weight_val
#print axioms protected_lcm_weight_dvd
#print axioms protected_lcm_normalized_digit
#print axioms protected_lcm_unit
#print axioms protected_actual_digit_pool
end Erdos287
