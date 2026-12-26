import ParityForcedRow
import EndpointHalfMass
open scoped BigOperators
namespace Erdos287

/-- Actual ordinary-prime passing implies divisibility in any
common cofactor denominator, retaining the exact selected cofactor set. -/
theorem actual_row_common_grid_pass (A J:Finset ℕ) (M p D:ℕ) [Fact p.Prime]
    (hpM:p≤M) (hh:M<p*p)
    (hA:∀ n∈A,0<n ∧ n≤M)
    (hJ:ordinaryRowCofactors A p⊆J)
    (hdiv:∀ c∈J,c∣D)
    (hpass:(∑ n∈A,Nat.lcmUpto M/n)%p=0) :
    p∣∑ c∈ordinaryRowCofactors A p,D/c := by
  classical
  let C:=ordinaryRowCofactors A p
  have hp:Nat.Prime p:=Fact.out
  have hC:=ordinary_row_cofactor_bounds A M p hp hh hA
  obtain ⟨hpd,hunit⟩:=high_prime_lcm_complement M p hp hpM hh
  have hunit':((Nat.lcmUpto M/p:ℕ):ZMod p)≠0 := fun hz=>hunit ((ZMod.natCast_eq_zero_iff _ _).mp hz)
  have hs:(∑ n∈A,((Nat.lcmUpto M/n:ℕ):ZMod p))=0 := by
    rw [←Nat.cast_sum]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_iff_mod_eq_zero.mpr hpass)
  rw [ordinary_row_sum A (Nat.lcmUpto M) M p hpd hh (fun n hn=>⟨(hA n hn).1,(hA n hn).2,Finset.dvd_lcm (Finset.mem_Icc.mpr (hA n hn))⟩)] at hs
  have hzero:(∑ c∈C,(c:ZMod p)⁻¹)=0:=(mul_eq_zero.mp hs).resolve_left hunit'
  have hnum:∀ c∈C,((D/c:ℕ):ZMod p)=(D:ZMod p)*(c:ZMod p)⁻¹ := by
    intro c hc
    have hco:0<c ∧ c≤M/p ∧ c.Coprime p:=hC c hc
    have hcD:=hdiv c (hJ hc)
    have he:((D/c:ℕ):ZMod p)*(c:ZMod p)=(D:ZMod p):=by rw [←Nat.cast_mul,Nat.div_mul_cancel hcD]
    have hn:(c:ZMod p)≠0:=by
      intro hz
      have hu:=ZMod.coe_mul_inv_eq_one c hco.2.2
      rw [hz,zero_mul] at hu
      exact zero_ne_one hu
    exact (eq_mul_inv_iff_mul_eq₀ hn).2 he
  have hsum:(∑ c∈C,((D/c:ℕ):ZMod p))=0 := by
    rw [Finset.sum_congr rfl hnum,←Finset.mul_sum,hzero,mul_zero]
  have hpd':p∣∑ c∈C,D/c:=by rw [←Nat.cast_sum] at hsum; exact (ZMod.natCast_eq_zero_iff _ _).mp hsum
  exact hpd'

/-- At actual endpoints 57 and 114, an ordinary prime constraint alone
forces the four carriers 57,76,95,114 in any sum-one list. -/
theorem row19_actual_anchors (A:Finset ℕ) (ha:57∈A)
    (hA:A⊆Finset.Icc 57 114) (hs:(∑ n∈A,(1:ℚ)/n)=1) :
    ({57,76,95,114}:Finset ℕ)⊆A := by
  letI:Fact (Nat.Prime 19):=⟨by decide⟩
  have hb:∀ n∈A,0<n ∧ n≤114:=by
    intro n hn
    have h:=Finset.mem_Icc.mp (hA hn)
    omega
  have hC:ordinaryRowCofactors A 19⊆({3,4,5,6}:Finset ℕ):=by
    intro c hc
    have h:=Finset.mem_Icc.mp (hA ((ordinary_row_image_mem A 19 c (by decide)).mp hc))
    simp
    omega
  have hpass:=sum_one_modular_pass A 114 19 hb
    (Finset.dvd_lcm (Finset.mem_Icc.mpr (by decide : 1≤19 ∧ 19≤114))) hs
  have hdiv:=actual_row_common_grid_pass A {3,4,5,6} 114 19 60 (by decide) (by decide) hb hC
    (by decide +kernel) hpass
  have hnon:(ordinaryRowCofactors A 19).Nonempty:=⟨3,(ordinary_row_image_mem A 19 3 (by decide)).mpr ha⟩
  have he:=row19_mixed_fixture _ (Finset.mem_powerset.mpr hC) hnon hdiv
  have hm (c:ℕ) (hc:c∈({3,4,5,6}:Finset ℕ)) : 19*c∈A:=
    (ordinary_row_image_mem A 19 c (by decide)).mp (he.symm ▸ hc)
  intro n hn
  simp at hn
  rcases hn with rfl|rfl|rfl|rfl
  · exact hm 3 (by decide)
  · exact hm 4 (by decide)
  · exact hm 5 (by decide)
  · exact hm 6 (by decide)
#print axioms actual_row_common_grid_pass
#print axioms row19_actual_anchors
end Erdos287
