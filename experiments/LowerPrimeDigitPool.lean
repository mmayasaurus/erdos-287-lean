import PrimeInteriorResidue
open scoped BigOperators
namespace Erdos287

/-- Every normalized nonzero digit is represented by an interior
site in each lower layer. This uses actual LCM weights, not
arbitrary prescribed residues. -/
theorem lower_prime_digit_pool (a M p j:ℕ) (hp:p.Prime)
    (hwide:2*a<M) (hj:j+2≤Nat.log p M)
    (r:ℤ) (hr0:0<r) (hr:r<p) :
    ∃ n:ℕ,a<n ∧ n<M ∧ ∃ c:ℕ,0<c ∧ c.Coprime p ∧ n=p^j*c ∧
      ∃ y:ℤ,((Nat.lcmUpto M/n:ℕ):ℤ)=(p:ℤ)^(Nat.log p M-j)*y ∧ y%p=r := by
  letI:Fact p.Prime:=⟨hp⟩
  let D:=Nat.lcmUpto M
  let e:=Nat.log p M
  obtain ⟨hd,hu⟩:=power_layer_lcm_unit M p
  have hrc:(r:ZMod p)≠0:=by
    have hrt:(0<r.toNat ∧ r.toNat<p):=by omega
    have he:(r:ZMod p)=(r.toNat:ZMod p):=by rw [←Int.cast_natCast,Int.toNat_of_nonneg hr0.le]
    intro hh
    rw [he] at hh
    exact (Nat.ne_of_gt hrt.1) ((ZMod.val_natCast_of_lt hrt.2).symm.trans (congrArg ZMod.val hh) |>.trans ZMod.val_zero)
  let z:=((D/p^e:ℕ):ZMod p)*(r:ZMod p)⁻¹
  have hz:z≠0:=mul_ne_zero hu (inv_ne_zero hrc)
  have hz0:0<z.val:=Nat.pos_of_ne_zero (fun h=>hz (ZMod.val_injective p (h.trans ZMod.val_zero.symm)))
  have hzlt:z.val<p:=ZMod.val_lt z
  obtain ⟨c,hc0,hcres,hl,hm⟩:=lower_prime_layer_residue a M p j z.val hp hwide hj ⟨hz0,hzlt⟩
  have hcop:c.Coprime p:=(hp.coprime_iff_not_dvd.mpr (fun h=>by
    have hh:=Nat.dvd_iff_mod_eq_zero.mp h;omega)).symm
  have hcZ:(c:ZMod p)=z:=by
    apply ZMod.val_injective
    rwa [ZMod.val_natCast]
  let n:=p^j*c
  have hnd:n∣D:=Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨Nat.mul_pos (pow_pos hp.pos _) hc0,hm.le⟩)
  obtain ⟨hdiv,hnorm⟩:=power_layer_normalized D p e j c (by omega) hd hc0 hcop hnd
  let y:ℕ:=D/n/p^(e-j)
  have hy:((D/n:ℕ):ℤ)=(p:ℤ)^(e-j)*(y:ℤ):=by
    exact_mod_cast (show D/n=p^(e-j)*y by dsimp [y];rw [Nat.mul_comm,Nat.div_mul_cancel hdiv])
  have hyZ:(y:ZMod p)=(r:ZMod p):=by
    change (y:ZMod p)=_
    rw [show (y:ZMod p)=((D/p^e:ℕ):ZMod p)*(c:ZMod p)⁻¹ from hnorm,hcZ]
    dsimp [z]
    field_simp
    exact div_self hu
  refine ⟨n,hl,hm,c,hc0,hcop,rfl,y,hy,?_⟩
  have hp':(0:ℤ)<p:=by exact_mod_cast hp.pos
  have hh:((y:ℤ)%p)=r%p:= (ZMod.intCast_eq_intCast_iff _ _ _).mp (by exact_mod_cast hyZ)
  rw [Int.emod_eq_of_lt hr0.le hr] at hh
  exact hh
#print axioms lower_prime_digit_pool
end Erdos287
