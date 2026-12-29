import ExactDyadicMultiplier
import RoughSupplyAssembly
open Filter
open scoped Topology BigOperators
namespace Erdos287
theorem eventual_rough_tagged_eligible_supply (d:ℕ) (hd:2≤d):
    ∃ D:ℕ,0<D∧∀ᶠ V:ℕ in atTop,
      ∃ Y:ℕ,Y^d≤2^(d*(4*d*d)+d)*V ∧
        ∀ U p:ℕ,0<U→U<V→V≤40*(V-U)→p.Prime→p≠2→
        ∃ E:Finset ℕ,E.Nonempty∧4*(V-U+1)≤D*E.card∧
        (∀ s∈E,0<s∧U≤s∧s≤V∧s%2=0∧s.factorization 2=1∧s.Coprime p∧boundedPrimePowers s Y) := by
  obtain ⟨ρ,hρ,hsupply⟩:=eventual_exact_dyadic_multiplier_supply d hd
  obtain ⟨D,hD⟩:=exists_nat_gt ((8:ℚ)/ρ)
  have hDpos:0<D:=by
    have h:(0:ℚ)<D:=(div_pos (by norm_num) hρ).trans hD
    exact_mod_cast h
  have hD':8≤ρ*D:=by
    have h:8<(D:ℚ)*ρ:=(div_lt_iff₀ hρ).mp hD
    linarith
  refine ⟨D,hDpos,?_⟩
  filter_upwards [hsupply] with V hV
  obtain ⟨Y,hY,hE⟩:=hV
  refine ⟨Y,hY,?_⟩
  intro U p hU hUV hw hp hp2
  obtain ⟨E,hden,hgood⟩:=hE U p hU hUV hw hp hp2
  obtain ⟨hEn,hbudget⟩:=rough_supply_density_budget U V D ρ E hUV hρ hD' hden
  refine ⟨E,hEn,hbudget,?_⟩
  intro s hs
  obtain ⟨h0,hlo,hhi,hval,hcop,hsm⟩:=hgood s hs
  have hpar:s%2=0:=Nat.mod_eq_zero_of_dvd ((Nat.prime_two.dvd_iff_one_le_factorization h0.ne').mpr (by omega))
  exact ⟨h0,hlo,hhi,hpar,hval,hcop,hsm⟩
#print axioms eventual_rough_tagged_eligible_supply
end Erdos287
