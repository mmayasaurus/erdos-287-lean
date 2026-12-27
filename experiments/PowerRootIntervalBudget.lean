import CyclicPowerFiberBudget
import UniformMultiplierPrimeHits
import Mathlib.Tactic
open scoped BigOperators
namespace Erdos287

/-- Count natural roots in a bounded interval via their quotient and
unit residue. No enumeration of the modulus is required in this bound. -/
theorem power_root_range_budget (A N j R : ℕ) [NeZero A]
    (a : (ZMod A)ˣ)
    (hR : (Finset.univ.filter (fun u : (ZMod A)ˣ => u^j=a)).card ≤ R) :
    ((Finset.range (N+1)).filter (fun x : ℕ => x.Coprime A ∧
      (x : ZMod A)^j = (a : ZMod A))).card ≤ (N/A+1)*R := by
  classical
  let S := (Finset.range (N+1)).filter (fun x : ℕ => x.Coprime A ∧
      (x : ZMod A)^j = (a : ZMod A))
  let U := Finset.univ.filter (fun u : (ZMod A)ˣ => u^j=a)
  let B := U.image (fun u : (ZMod A)ˣ => (u : ZMod A))
  let f : ℕ → ℕ × ZMod A := fun x => (x/A, (x : ZMod A))
  have hinj : Function.Injective f := by
    intro x y h
    have hq : x/A=y/A := congrArg Prod.fst h
    have hr : x%A=y%A := (ZMod.natCast_eq_natCast_iff' x y A).mp (congrArg Prod.snd h)
    calc
      x = x%A + A*(x/A) := (Nat.mod_add_div x A).symm
      _ = y%A + A*(y/A) := by rw [hq,hr]
      _ = y := Nat.mod_add_div y A
  have hsub : S.image f ⊆ (Finset.range (N/A+1)).product B := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hxN,hcop,hpow⟩ := Finset.mem_filter.mp hx
    apply Finset.mem_product.mpr
    constructor
    · apply Finset.mem_range.mpr
      have hh : x≤N := by have := Finset.mem_range.mp hxN; omega
      exact Nat.lt_succ_of_le (Nat.div_le_div_right hh)
    · apply Finset.mem_image.mpr
      refine ⟨ZMod.unitOfCoprime x hcop, ?_, ZMod.coe_unitOfCoprime x hcop⟩
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      apply Units.ext
      simpa only [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime] using hpow
  change S.card ≤ (N/A+1)*R
  rw [←Finset.card_image_of_injective S hinj]
  calc
    _ ≤ ((Finset.range (N/A+1)).product B).card := Finset.card_le_card hsub
    _ = (N/A+1)*B.card := by simpa using Finset.card_product (Finset.range (N/A+1)) B
    _ ≤ (N/A+1)*R := Nat.mul_le_mul_left _ ((Finset.card_image_le).trans hR)

#print axioms power_root_range_budget
end Erdos287

namespace Erdos287
/-- Odd and dyadic carriers both satisfy a uniform quadratic root
budget over the natural range, for a second distinct odd prime. -/
theorem two_prime_power_root_range_budget (p l e N j : ℕ)
    [NeZero (p^e)] [NeZero l] [NeZero (p^e*l)]
    (hp:p.Prime) (hl:l.Prime) (hl2:l≠2) (hne:p≠l)
    (he:0<e) (hj:0<j) (a:(ZMod (p^e*l))ˣ) :
    ((Finset.range (N+1)).filter (fun x : ℕ => x.Coprime (p^e*l) ∧
      (x : ZMod (p^e*l))^j = (a : ZMod (p^e*l)))).card ≤
      (N/(p^e*l)+1)*(2*j*j) := by
  apply power_root_range_budget
  by_cases hp2:p=2
  · subst p
    exact dyadic_two_prime_power_fiber_budget l e j hl hl2 hj a
  · exact (odd_two_prime_power_fiber_budget p l e j hp hl hp2 hl2 hne he hj a).trans (Nat.mul_le_mul_right j (by omega))

#print axioms two_prime_power_root_range_budget
end Erdos287

namespace Erdos287
/-- If every bad multiplier has a root witness and different
multipliers cannot share a witness, the integer-root bound transfers
without any primality test on those witnesses. -/
theorem multiplier_root_witness_budget (A N j R : ℕ) [NeZero A]
    (a : (ZMod A)ˣ) (S:Finset ℕ) (f:ℕ→ℕ)
    (hR : (Finset.univ.filter (fun u:(ZMod A)ˣ=>u^j=a)).card≤R)
    (hf : ∀ s∈S, f s≤N ∧ (f s).Coprime A ∧
      (f s:ZMod A)^j=(a:ZMod A))
    (hcontact : ∀ s∈S, ∀ t∈S, f s=f t → s=t) :
    S.card≤(N/A+1)*R := by
  rw [←Finset.card_image_of_injOn (fun _ hs _ ht h => hcontact _ hs _ ht h)]
  refine le_trans (Finset.card_le_card (t := (Finset.range (N+1)).filter
      (fun x : ℕ => x.Coprime A ∧ (x:ZMod A)^j=(a:ZMod A))) ?_) ?_
  · intro x hx
    obtain ⟨s,hs,rfl⟩:=Finset.mem_image.mp hx
    obtain ⟨hN,hcop,hpow⟩:=hf s hs
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hcop,hpow⟩
  · exact power_root_range_budget A N j R a hR

#print axioms multiplier_root_witness_budget
end Erdos287

namespace Erdos287
/-- For a single signed, fixed-cofactor contact family, the base of a
proper power is restricted to one unit power fiber. -/
theorem proper_power_contact_root_budget (A N m j R : ℕ) [NeZero A]
    (hmA:m.Coprime A) (hj:0<j)
    (a: (ZMod A)ˣ) (σ:ℤ) (hσ:σ=1∨σ= -1)
    (ha:(m:ZMod A)*(a:ZMod A)=(σ:ZMod A))
    (hR:(Finset.univ.filter (fun u:(ZMod A)ˣ=>u^j=a)).card≤R)
    (S:Finset ℕ) (f:ℕ→ℕ)
    (hf:∀ s∈S, f s≤N ∧ (A:ℤ)*s+σ=m*(f s:ℤ)^j) :
    S.card≤(N/A+1)*R := by
  apply multiplier_root_witness_budget A N j R a S f hR
  · intro s hs
    obtain ⟨hN,hcontact⟩:=hf s hs
    have hc:(A:ℤ)*s+σ=m*((f s)^j:ℕ) := by push_cast; exact hcontact
    have hcp := (multiplier_contact_coprime A s m ((f s)^j) σ hσ hc).2
    have hcop : (f s).Coprime A := by
      exact (Nat.coprime_pow_left_iff hj (f s) A).mp hcp.symm
    have hres:=multiplier_contact_reduced_class A m s ((f s)^j) σ hc
    have hmul: (m:ZMod A)*(f s:ZMod A)^j=(m:ZMod A)*(a:ZMod A) := by
      rw [ha]
      simpa only [Nat.cast_pow] using hres
    refine ⟨hN,hcop,?_⟩
    exact (ZMod.unitOfCoprime m hmA).isUnit.mul_left_cancel (by simpa only [ZMod.coe_unitOfCoprime] using hmul)
  · intro s hs t ht he
    have h1:=(hf s hs).2
    have h2:=(hf t ht).2
    rw [he] at h1
    have hA:0<A:=Nat.pos_of_ne_zero (NeZero.ne A)
    have hh:(A:ℤ)*s=(A:ℤ)*t:=by linarith
    exact Nat.eq_of_mul_eq_mul_left hA (by exact_mod_cast hh)

#print axioms proper_power_contact_root_budget
end Erdos287
