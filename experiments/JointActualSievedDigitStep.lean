import ActualSievedDigitPool
import JointLayerBudget
import JointRepairSchedule
import LowerPrimeDigitPool
open scoped BigOperators
namespace Erdos287

/-- A coprime CRT reserve can supply a single actual cleared
digit while maintaining full precision at every other tracked
prime. Neighbor blocking is charged against high-row periods
and earlier individual deletions. -/
theorem joint_actual_sieved_digit_step (a M p j C B X:ℕ) (hp:p.Prime)
    (hj:1≤j) (hje:j≤Nat.log p M) (hC:0<C) (hpc:p.Coprime C)
    (hwide:a+p^j*p*X<M) (hB:0<B)
    (F G P:Finset ℕ) (Q:ℕ→ℕ)
    (hP:∀ q∈P,q.Prime ∧ q≠p) (hCeq:C=∏ q∈P,q)
    (hbudget:(B:ℚ)≤(X:ℚ)/(P.card+1:ℕ)-(2:ℚ)^P.card)
    (hQ:∀ q∈P,0<Q q ∧ (p^j).Coprime (Q q))
    (hF:∀ n∈F,p^j∣n ∨ ∃ q∈P,Q q∣n)
    (hcard:(∑ q∈P,2*(M/(p^j*Q q)+1))+2*G.card<B)
    (N:ℤ) (hN:(p:ℤ)^(Nat.log p M-j)∣N) :
    (p:ℤ)^(Nat.log p M-j+1)∣N ∨
      ∃ n:ℕ,a<n ∧ n<M ∧ p^j∣n ∧ n.factorization p=j ∧ n.Coprime C ∧
        n-1∉F∪G ∧ n+1∉F∪G ∧
        (p:ℤ)^(Nat.log p M-j+1)∣N-((Nat.lcmUpto M/n:ℕ):ℤ) := by
  classical
  letI:Fact p.Prime:=⟨hp⟩
  let D:=Nat.lcmUpto M
  let e:=Nat.log p M
  by_cases ht:(p:ℤ)^(e-j+1)∣N
  · exact Or.inl ht
  right
  obtain ⟨x,hx⟩:=hN
  let r:=x%p
  have hp':(0:ℤ)<p:=by exact_mod_cast hp.pos
  have hr0:0≤r:=Int.emod_nonneg _ hp'.ne'
  have hrlt:r<p:=Int.emod_lt_of_pos _ hp'
  have hr:r≠0:=by
    intro h
    apply ht
    obtain ⟨k,hk⟩:=Int.dvd_iff_emod_eq_zero.mpr (show x%(p:ℤ)=0 from h)
    use k
    rw [hx,hk,pow_succ]
    ring
  have hrZ:(r:ZMod p)≠0:=by
    have hrt:0<r.toNat ∧ r.toNat<p:=by omega
    intro hh
    have he:(r:ZMod p)=(r.toNat:ZMod p):=by rw [←Int.cast_natCast,Int.toNat_of_nonneg hr0]
    rw [he] at hh
    have hv:=congrArg ZMod.val hh
    rw [ZMod.val_natCast_of_lt hrt.2,ZMod.val_zero] at hv
    omega
  obtain ⟨hd,hu⟩:=power_layer_lcm_unit M p
  let z:=((D/p^e:ℕ):ZMod p)*(r:ZMod p)⁻¹
  have hz:z≠0:=mul_ne_zero hu (inv_ne_zero hrZ)
  have hz0:0<z.val:=Nat.pos_of_ne_zero (fun h=>hz (ZMod.val_injective p (h.trans ZMod.val_zero.symm)))
  obtain ⟨S,hSc,hS''⟩:=actual_sieved_digit_pool a M p j z.val X B P hp hP ⟨hz0,ZMod.val_lt z⟩ hwide hbudget
  have hS:∀ n∈S,a<n ∧ n<M ∧ ∃ c:ℕ,n=p^j*c ∧ c%p=z.val ∧ c.Coprime C ∧ n.Coprime C:=by simpa [hCeq] using hS''
  have hS':∀ n∈S,0<n ∧ n≤M ∧ p^j∣n:=by
    intro n hn
    obtain ⟨hl,hm,c,he,_,_,_⟩:=hS n hn
    exact ⟨by omega,hm.le,⟨c,he⟩⟩
  have hpow:1<p^j:=by
    have hh:p^1≤p^j:=Nat.pow_le_pow_right hp.pos hj
    simpa using hp.one_lt.trans_le (by simpa using hh)
  obtain ⟨n,hn,hnl,hnu⟩:=joint_layer_available S F G P Q (p^j) M hS' hpow hQ hF (hcard.trans_le hSc)
  obtain ⟨hl,hm,c,hnc,hcres,hcC,hnC⟩:=hS n hn
  have hc0:0<c:=by
    by_contra! h
    have hc0:c=0:=by omega
    rw [hc0,mul_zero] at hnc
    omega
  have hcop:c.Coprime p:=(hp.coprime_iff_not_dvd.mpr (fun h=>by
    have hh:=Nat.dvd_iff_mod_eq_zero.mp h;omega)).symm
  have hcZ:(c:ZMod p)=z:=by
    apply ZMod.val_injective
    rwa [ZMod.val_natCast]
  have hnd:p^j*c∣D:=Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨Nat.mul_pos (pow_pos hp.pos _) hc0,by omega⟩)
  obtain ⟨hdiv,hnorm⟩:=power_layer_normalized D p e j c hje hd hc0 hcop hnd
  let y:ℕ:=D/(p^j*c)/p^(e-j)
  have hy:((D/n:ℕ):ℤ)=(p:ℤ)^(e-j)*(y:ℤ):=by
    rw [hnc]
    exact_mod_cast (show D/(p^j*c)=p^(e-j)*y by dsimp [y];rw [Nat.mul_comm (p^(e-j)),Nat.div_mul_cancel hdiv])
  have hyZ:(y:ZMod p)=(r:ZMod p):=by
    rw [show (y:ZMod p)=((D/p^e:ℕ):ZMod p)*(c:ZMod p)⁻¹ from hnorm,hcZ]
    dsimp [z]
    field_simp
    exact div_self hu
  have hh:((y:ℤ)%p)=r%p:=(ZMod.intCast_eq_intCast_iff _ _ _).mp (by exact_mod_cast hyZ)
  rw [Int.emod_eq_of_lt hr0 hrlt] at hh
  have hmod:(p:ℤ)∣x-y:=by
    apply Int.modEq_iff_dvd.mp
    symm
    exact hh.symm
  have hval:n.factorization p=j:=by
    rw [hnc,Nat.factorization_mul (pow_pos hp.pos _).ne' hc0.ne',Finsupp.add_apply,Nat.Prime.factorization_pow hp]
    have hz:c.factorization p=0:=Nat.factorization_eq_zero_of_not_dvd (hp.coprime_iff_not_dvd.mp hcop.symm)
    simp [hz]
  refine ⟨n,hl,hm,⟨c,hnc⟩,hval,hnC,hnl,hnu,?_⟩
  exact clear_next_prime_digit p (e-j) N _ x y hx hy hmod
#print axioms joint_actual_sieved_digit_step
end Erdos287
