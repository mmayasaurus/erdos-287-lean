import JointActualSievedDigitStep
open scoped BigOperators
namespace Erdos287

/-- Pick a specific residue from a preallocated reserve, after
at most two forbidden neighbors per earlier correction. -/
theorem protected_prime_digit_step (M p j:ℕ) (hp:p.Prime)
    (hj:1≤j) (hje:j≤Nat.log p M) (F G R:Finset ℕ)
    (Pool:ℕ→Finset ℕ) (N:ℤ)
    (hpool:∀ (r:ℕ), (0 < r) → (r < p) →2*G.card<(Pool r).card ∧
      ∀ n∈Pool r,0<n ∧ n≤M ∧ n∈R ∧ n-1∉F ∧ n+1∉F ∧
        ∃ c:ℕ,n=p^j*c ∧ c%p=r)
    (hN:(p:ℤ)^(Nat.log p M-j)∣N) :
    (p:ℤ)^(Nat.log p M-j+1)∣N ∨
    ∃ n∈R,0<n ∧ n≤M ∧ n.factorization p=j ∧
      n-1∉F∪G ∧ n+1∉F∪G ∧
      ((p:ℤ)^(Nat.log p M-j+1)∣N-((Nat.lcmUpto M/n:ℕ):ℤ)) ∧ ∃ z,0<z ∧ z<p ∧ n∈Pool z := by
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
  obtain ⟨hc,hsite⟩:=hpool z.val hz0 (ZMod.val_lt z)
  obtain ⟨n,hn,hnl,hnu⟩:=free_nonadjacent_pool (Pool z.val) G (fun n hn=>(hsite n hn).1) hc
  obtain ⟨hn0,hnM,hnR,hnF1,hnF2,c,hnc,hcres⟩:=hsite n hn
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
  refine ⟨n,hnR,hn0,hnM,hval,by simp [hnF1,hnl],by simp [hnF2,hnu],?_⟩
  exact ⟨clear_next_prime_digit p (e-j) N _ x y hx hy hmod,z.val,hz0,ZMod.val_lt z,hn⟩
#print axioms protected_prime_digit_step
end Erdos287
