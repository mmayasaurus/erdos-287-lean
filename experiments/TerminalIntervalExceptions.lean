import ReciprocalNumeratorEntropy
import OrdinaryPrimeRowTransfer
open scoped BigOperators
namespace Erdos287

/-- A common actual cofactor pool, possibly much smaller than
[1,K], controls the exceptional prime count through the distinct
numerator image. The zero numerator is excluded exactly. -/
theorem common_pool_exception_budget (J P:Finset ℕ) (D L B:ℕ)
    (hD:0<D) (hJ:∀ c∈J,0<c ∧ c∣D)
    (hP:∀ p∈P,p.Prime ∧ L≤p)
    (hsize:∑ c∈J,D/c<L^(B+1)) :
    (possibleBadPrimes P (numeratorValues J D)).card≤((subsetValues J (fun c=>(1:ℚ)/c)).card-1)*B := by
  classical
  have hN:∀ n∈numeratorValues J D,0<n→n<L^(B+1) := by
    intro n hn _
    obtain ⟨S,hS,rfl⟩:=Finset.mem_image.mp hn
    exact (Finset.sum_le_sum_of_subset (Finset.mem_powerset.mp hS)).trans_lt hsize
  have hh:=distinct_numerator_exception_budget P (numeratorValues J D) L B hP hN
  have hz:0∈numeratorValues J D:=Finset.mem_image.mpr ⟨∅,by simp,by simp⟩
  have he:(numeratorValues J D).filter (fun n=>0<n)=(numeratorValues J D).erase 0 := by
    ext n
    simp only [Finset.mem_filter,Finset.mem_erase]
    exact ⟨fun h=>⟨Nat.pos_iff_ne_zero.mp h.2,h.1⟩,fun h=>⟨h.2,Nat.pos_of_ne_zero h.1⟩⟩
  rw [he,Finset.card_erase_of_mem hz,numerator_values_card J D hD hJ] at hh
  exact hh

/-- Actual ordinary-row weights in any passing mask force a
positive numerator from its available common cofactor pool. -/
theorem common_pool_retained_exception (A J P:Finset ℕ) (M p D:ℕ) [Fact p.Prime]
    (hpp:p∈P) (hpM:p≤M) (hh:M<p*p)
    (hA:∀ n∈A,0<n ∧ n≤M)
    (hJ:ordinaryRowCofactors A p⊆J)
    (hD:0<D) (hdiv:∀ c∈J,c∣D)
    (hpass:(∑ n∈A,Nat.lcmUpto M/n)%p=0)
    (hsel:(ordinaryRowCofactors A p).Nonempty) :
    p∈possibleBadPrimes P (numeratorValues J D) := by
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
  have hpos:0<∑ c∈C,D/c := by
    obtain ⟨c,hc⟩:=hsel
    exact lt_of_lt_of_le (Nat.div_pos (Nat.le_of_dvd hD (hdiv c (hJ hc))) (hC c hc).1)
      (Finset.single_le_sum (f:=fun c=>D/c) (fun _ _=>Nat.zero_le _) hc)
  exact Finset.mem_filter.mpr ⟨hpp,∑ c∈C,D/c,
    Finset.mem_image.mpr ⟨C,Finset.mem_powerset.mpr hJ,rfl⟩,hpos,hpd'⟩
#print axioms common_pool_exception_budget
#print axioms common_pool_retained_exception
end Erdos287
