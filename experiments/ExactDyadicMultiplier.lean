import GeneralRootSmoothTransfer
import ProtectedMultiplierPower
open Filter
open scoped Topology BigOperators
namespace Erdos287
theorem factorization_two_of_odd (s:ℕ) (hs:s%2=1):s.factorization 2=0:=
  Nat.factorization_eq_zero_of_not_dvd (fun h=>by have hh:=Nat.mod_eq_zero_of_dvd h;omega)

theorem twice_odd_multiplier_properties (s p Y:ℕ)
    (hs:0<s) (hodd:s%2=1) (hp:p.Prime) (hp2:p≠2)
    (hc:s.Coprime p) (hsm:boundedPrimePowers s Y):
    (2*s).factorization 2=1 ∧ (2*s).Coprime p ∧ boundedPrimePowers (2*s) (2*Y) := by
  refine ⟨?_,Nat.Coprime.mul_left ((Nat.coprime_primes Nat.prime_two hp).mpr (Ne.symm hp2)) hc,?_⟩
  · rw [Nat.factorization_mul (by decide) hs.ne',Finsupp.add_apply,
      Nat.prime_two.factorization_self,factorization_two_of_odd s hodd,add_zero]
  · exact bounded_prime_powers_mul 2 s 2 Y (by decide) hs.ne'
      (small_factor_power_bound 2 2 (by decide) le_rfl) hsm

/-- At a fixed relative interval width, there is a positive-density
smooth multiplier supply with exactly one factor of two. -/
theorem eventual_exact_dyadic_multiplier_supply (d:ℕ) (hd:2≤d):
    ∃ ρ:ℚ,0<ρ∧∀ᶠ V:ℕ in atTop,∃ Y:ℕ,Y^d≤2^(d*(4*d*d)+d)*V∧
    ∀ U p:ℕ,0<U→U<V→V≤40*(V-U)→p.Prime→p≠2→
      ∃ E:Finset ℕ,ρ*((V-U:ℕ):ℚ)≤E.card∧
      ∀ s∈E,0<s∧U≤s∧s≤V∧s.factorization 2=1∧s.Coprime p∧boundedPrimePowers s Y := by
  classical
  obtain ⟨ρ,hρ,hsupply⟩:=eventual_general_root_buffer_supply d 80 hd (by decide)
  rw [eventually_atTop] at hsupply
  obtain ⟨V0,hV0⟩:=hsupply
  refine ⟨ρ/4,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (max 320 (2*V0+2))] with V hV
  let V':=V/2
  have htop:V0≤V':=by dsimp [V'];omega
  obtain ⟨Y,hY,hpool⟩:=hV0 V' htop
  refine ⟨2*Y,?_,?_⟩
  · calc
      (2*Y)^d=2^d*Y^d:=mul_pow _ _ _
      _≤2^d*(2^(d*(4*d*d))*V'):=Nat.mul_le_mul_left _ hY
      _=2^(d*(4*d*d)+d)*V':=by rw [pow_add];ring
      _≤2^(d*(4*d*d)+d)*V:=Nat.mul_le_mul_left _ (Nat.div_le_self _ _)
  intro U p hU hUV hw hp hp2
  let U':=(U+1)/2
  have hU0:0<U':=by dsimp [U'];omega
  have hw0:4≤V-U:=by omega
  have hwidth:V-U≤4*(V'-U'):=by dsimp [U',V'];omega
  have hUV':U'≤V':=by dsimp [U',V'];omega
  have hw':V'≤80*(V'-U'):=by
    have h1:=Nat.mul_le_mul_left 40 hwidth
    dsimp [V'] at *
    omega
  let S:=(@Finset.filter ℕ (fun s=>boundedPrimePowers s Y) (Classical.decPred _)
    (@Finset.filter ℕ (fun s=>s%2=1∧s.Coprime p∧∀ q:ℕ,q.Prime→q∣s→q≤Y)
     (Classical.decPred _) (Finset.Icc U' V')))
  have hsupply':ρ*((V'-U':ℕ):ℚ)≤S.card:=hpool U' 1 p hU0 hUV' hw' hp hp2 (by decide)
  let E:=S.image (fun s=>2*s)
  have hcard:E.card=S.card:=Finset.card_image_of_injective _ (fun x y h=>by omega)
  refine ⟨E,?_,?_⟩
  · rw [hcard]
    have hh:((V-U:ℕ):ℚ)≤4*((V'-U':ℕ):ℚ):=by exact_mod_cast hwidth
    nlinarith only [hsupply',mul_le_mul_of_nonneg_left hh hρ.le]
  · intro x hx
    obtain ⟨s,hs,rfl⟩:=Finset.mem_image.mp hx
    obtain ⟨hinner,hsm⟩:=(@Finset.mem_filter ℕ _ (Classical.decPred _) _ _).mp hs
    obtain ⟨hI,hodd,hcop,hpows⟩:=(@Finset.mem_filter ℕ _ (Classical.decPred _) _ _).mp hinner
    obtain ⟨hlo,hhi⟩:=Finset.mem_Icc.mp hI
    have hs0:0<s:=hU0.trans_le hlo
    obtain ⟨hval,hcop',hsm'⟩:=twice_odd_multiplier_properties s p Y hs0 hodd hp hp2 hcop hsm
    exact ⟨by omega,by dsimp [U'] at hlo;omega,by dsimp [V'] at hhi;omega,hval,hcop',hsm'⟩
#print axioms twice_odd_multiplier_properties
#print axioms eventual_exact_dyadic_multiplier_supply
end Erdos287
