import ActualInverseDigitPool
import PrimeDigitCorrection
open scoped BigOperators
namespace Erdos287

/-- The cleared weight normalized by its existing p-adic precision
is exactly a common unit times the inverse cofactor, at any
prime-power layer, not just ordinary primes. -/
theorem power_layer_normalized (D p e j c:ℕ) [Fact p.Prime]
    (hje:j≤e) (hD:p^e∣D) (hc:0<c) (hcop:c.Coprime p)
    (hnd:p^j*c∣D) :
    p^(e-j)∣D/(p^j*c) ∧
      (((D/(p^j*c))/p^(e-j):ℕ):ZMod p)=((D/p^e:ℕ):ZMod p)*(c:ZMod p)⁻¹ := by
  have hp:Nat.Prime p:=Fact.out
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

/-- The remaining clearing unit for the universal LCM is nonzero
at the exact top valuation e. -/
theorem power_layer_lcm_unit (M p:ℕ) [Fact p.Prime] :
    let e:=Nat.log p M
    p^e∣Nat.lcmUpto M ∧ ((Nat.lcmUpto M/p^e:ℕ):ZMod p)≠0 := by
  dsimp only
  have hp:Nat.Prime p:=Fact.out
  have he: (Nat.lcmUpto M).factorization p=Nat.log p M:=Nat.factorization_lcmUpto M hp
  have hd:p^Nat.log p M∣Nat.lcmUpto M:=(hp.pow_dvd_iff_le_factorization (Nat.lcmUpto_ne_zero M)).2 (by rw [he])
  refine ⟨hd,?_⟩
  intro hz
  have hpdiv := (ZMod.natCast_eq_zero_iff _ _).mp hz
  have hmore:p^(Nat.log p M+1)∣Nat.lcmUpto M := by
    rw [pow_succ,Nat.mul_comm]
    have hh:=Nat.mul_dvd_mul_right hpdiv (p^Nat.log p M)
    rwa [Nat.div_mul_cancel hd] at hh
  have h := (hp.pow_dvd_iff_le_factorization (Nat.lcmUpto_ne_zero M)).mp hmore
  omega

/-- Actual normalized weights remain injective on any cofactor
pool with distinct residues; repeated cofactor classes may be
deduplicated first. -/
theorem layer_normalized_injective (M p j:ℕ) [Fact p.Prime]
    (hj:j≤Nat.log p M) (C:Finset ℕ)
    (hC:∀ c∈C,0<c ∧ c.Coprime p ∧ p^j*c≤M)
    (hinj:Set.InjOn (fun c:ℕ=>(c:ZMod p)) C) :
    Set.InjOn (fun c:ℕ=>(((Nat.lcmUpto M/(p^j*c))/p^(Nat.log p M-j):ℕ):ZMod p)) C ∧
      ∀ c∈C,(((Nat.lcmUpto M/(p^j*c))/p^(Nat.log p M-j):ℕ):ZMod p)≠0 := by
  have hp:Nat.Prime p:=Fact.out
  obtain ⟨hd,hu⟩:=power_layer_lcm_unit M p
  have he:∀ c∈C,(((Nat.lcmUpto M/(p^j*c))/p^(Nat.log p M-j):ℕ):ZMod p)=
      ((Nat.lcmUpto M/p^Nat.log p M:ℕ):ZMod p)*(c:ZMod p)⁻¹ := by
    intro c hc
    obtain ⟨hc0,hcop,hcM⟩:=hC c hc
    exact (power_layer_normalized (Nat.lcmUpto M) p (Nat.log p M) j c hj hd hc0 hcop
      (Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨Nat.mul_pos (pow_pos hp.pos _) hc0,hcM⟩))).2
  constructor
  · intro c hc d hd' hh
    change (((Nat.lcmUpto M/(p^j*c))/p^(Nat.log p M-j):ℕ):ZMod p)=
      (((Nat.lcmUpto M/(p^j*d))/p^(Nat.log p M-j):ℕ):ZMod p) at hh
    rw [he c hc,he d hd'] at hh
    exact hinj hc hd' (inv_injective (mul_left_cancel₀ hu hh))
  · intro c hc
    rw [he c hc]
    apply mul_ne_zero hu (inv_ne_zero _)
    intro hz
    have hu' := ZMod.coe_mul_inv_eq_one c (hC c hc).2.1
    rw [hz,zero_mul] at hu'
    exact zero_ne_one hu'
#print axioms power_layer_normalized
#print axioms power_layer_lcm_unit
#print axioms layer_normalized_injective
end Erdos287
