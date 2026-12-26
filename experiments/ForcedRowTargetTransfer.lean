import ForcedRowTargetInterval
import OrdinaryPrimeRowTransfer
open scoped BigOperators
namespace Erdos287

/-- The actual cleared ordinary row passes the forced interval
test, with any chosen common cofactor denominator D. -/
theorem actual_forced_row_numerator (A J:Finset ℕ) (M p D:ℕ) [Fact p.Prime]
    (hpM:p≤M) (hph:M<p*p) (hA:∀ n∈A,0<n ∧ n≤M)
    (hpool:ordinaryRowCofactors A p⊆J) (hdiv:∀ c∈J,c∣D)
    (hpass:(∑ n∈A,Nat.lcmUpto M/n)%p=0) :
    p∣∑ c∈ordinaryRowCofactors A p,D/c := by
  have hp:Nat.Prime p:=Fact.out
  let C:=ordinaryRowCofactors A p
  have hC:=ordinary_row_cofactor_bounds A M p hp hph hA
  obtain ⟨hpd,hunit⟩:=high_prime_lcm_complement M p hp hpM hph
  have hunit':((Nat.lcmUpto M/p:ℕ):ZMod p)≠0:=fun hz=>hunit ((ZMod.natCast_eq_zero_iff _ _).mp hz)
  have hs:(∑ n∈A,((Nat.lcmUpto M/n:ℕ):ZMod p))=0:=by
    rw [←Nat.cast_sum]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_iff_mod_eq_zero.mpr hpass)
  rw [ordinary_row_sum A (Nat.lcmUpto M) M p hpd hph
    (fun n hn=>⟨(hA n hn).1,(hA n hn).2,Finset.dvd_lcm (Finset.mem_Icc.mpr (hA n hn))⟩)] at hs
  have hzero:(∑ c∈C,(c:ZMod p)⁻¹)=0:=(mul_eq_zero.mp hs).resolve_left hunit'
  have he:∀ c∈C,((D/c:ℕ):ZMod p)=(D:ZMod p)*(c:ZMod p)⁻¹:=by
    intro c hc
    have hco:=hC c hc
    have hcD:=hdiv c (hpool hc)
    have hmul:((D/c:ℕ):ZMod p)*(c:ZMod p)=(D:ZMod p):=by rw [←Nat.cast_mul,Nat.div_mul_cancel hcD]
    have hne:(c:ZMod p)≠0:=by
      intro hz
      have hh:=ZMod.coe_mul_inv_eq_one c hco.2.2
      rw [hz,zero_mul] at hh
      exact zero_ne_one hh
    exact (eq_mul_inv_iff_mul_eq₀ hne).2 hmul
  have hsum:(∑ c∈C,((D/c:ℕ):ZMod p))=0:=by rw [Finset.sum_congr rfl he,←Finset.mul_sum,hzero,mul_zero]
  rw [←Nat.cast_sum] at hsum
  exact (ZMod.natCast_eq_zero_iff _ _).mp hsum

theorem actual_forced_row_target (A J F U:Finset ℕ) (M p D:ℕ) [Fact p.Prime]
    (hpM:p≤M) (hph:M<p*p) (hA:∀ n∈A,0<n ∧ n≤M)
    (hpool:ordinaryRowCofactors A p⊆J) (hdiv:∀ c∈J,c∣D)
    (hF:∀ c∈F,p*c∈A)
    (hU:∀ c∈J,p*c∈A→c∈F ∨ c∈U)
    (hpass:(∑ n∈A,Nat.lcmUpto M/n)%p=0)
    (hbad:(∑ c∈F,D/c+p-1)/p >
      ((∑ c∈F,D/c)+(∑ c∈U,D/c))/p) : False := by
  have hp:Nat.Prime p:=Fact.out
  have hF':F⊆ordinaryRowCofactors A p:=fun c hc=>(ordinary_row_image_mem A p c hp.pos).mpr (hF c hc)
  have hS:ordinaryRowCofactors A p⊆F∪U:=fun c hc=>Finset.mem_union.mpr (hU c (hpool hc) ((ordinary_row_image_mem A p c hp.pos).mp hc))
  exact forced_row_num_bound p D F U _ hp.pos hF' hS
    (actual_forced_row_numerator A J M p D hpM hph hA hpool hdiv hpass) hbad
#print axioms actual_forced_row_numerator
#print axioms actual_forced_row_target
end Erdos287
