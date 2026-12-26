import CRTInteriorPool
import PrimeTwoLayerEndpointIff
open scoped BigOperators
namespace Erdos287

/-- A full residue reserve of a layer can be chosen with the
cofactor congruent to 1 modulo the product of all other watched
primes. Every resulting weight is invisible to those other primes. -/
theorem joint_crt_digit_pool (a M p j C r B:ℕ) (hp:p.Prime)
    (hC:0<C) (hcop:p.Coprime C) (hr:0<r ∧ r<p)
    (hwide:a+p^j*(p*C)*B<M) (hB:0<B) :
    ∃ S:Finset ℕ,S.card=B ∧ ∀ n∈S,a<n ∧ n<M ∧
      ∃ c:ℕ,n=p^j*c ∧ c%p=r ∧ c.Coprime C ∧ n.Coprime C := by
  classical
  obtain ⟨z,hz⟩:=Nat.chineseRemainder hcop r 1
  let t:=z%(p*C)
  have hpC:0<p*C:=Nat.mul_pos hp.pos hC
  have ht:t<p*C:=Nat.mod_lt _ hpC
  have htP:t%p=r:=by
    have h1:z≡t [MOD p*C]:=by simp [Nat.ModEq,t]
    have h2:=h1.of_dvd (dvd_mul_right p C)
    have hh:t%p=r%p:=h2.symm.trans hz.1
    exact Eq.trans hh (Nat.mod_eq_of_lt hr.2)
  have htC:t≡1 [MOD C]:=by
    have h1:z≡t [MOD p*C]:=by simp [Nat.ModEq,t]
    exact (h1.of_dvd (dvd_mul_left C p)).symm.trans hz.2
  obtain ⟨S,hS,hh⟩:=interior_class_pool a M (p^j) (p*C) t B
    (pow_pos hp.pos _) hpC ht hwide hB
  refine ⟨S,hS,?_⟩
  intro n hn
  obtain ⟨hl,hu,hdiv,hmod⟩:=hh n hn
  let c:=n/p^j
  have hc:p^j*c=n:=by simpa [c,Nat.mul_comm] using Nat.div_mul_cancel hdiv
  have hcmod:c≡t [MOD p*C]:=by
    change c%(p*C)=t%(p*C)
    rw [Nat.mod_eq_of_lt ht]
    exact hmod
  have hcP:c%p=r:=by
    have hh:=hcmod.of_dvd (dvd_mul_right p C)
    change c%p=t%p at hh
    omega
  have hcC:c≡1 [MOD C]:=(hcmod.of_dvd (dvd_mul_left C p)).trans htC
  have hco:c.Coprime C:=by
    have h:=hcC.gcd_eq
    simpa using h
  have hnc:n.Coprime C:=by rw [←hc];exact (hcop.pow_left _).mul_left hco
  exact ⟨hl,hu,c,hc.symm,hcP,hco,hnc⟩

/-- Coprime repair denominators do not disturb any full precision
at another watched prime. -/
theorem coprime_weight_full_precision (M q n:ℕ) (hq:q.Prime)
    (hn:0<n ∧ n≤M) (hc:n.Coprime q) :
    q^Nat.log q M∣Nat.lcmUpto M/n := by
  letI:Fact q.Prime:=⟨hq⟩
  have hd:q^Nat.log q M∣Nat.lcmUpto M:=(power_layer_lcm_unit M q).1
  have hnD:n∣Nat.lcmUpto M:=Finset.dvd_lcm (Finset.mem_Icc.mpr hn)
  have hh:q^Nat.log q M∣(Nat.lcmUpto M/n)*n:=by rw [Nat.div_mul_cancel hnD];exact hd
  exact (hc.symm.pow_left _).dvd_of_dvd_mul_right hh
#print axioms joint_crt_digit_pool
#print axioms coprime_weight_full_precision
end Erdos287
