import XingCarrierIntervalPool
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 500000

/-- Concrete carrier construction replaces the abstract cover and carrier
hypotheses. What remains is a quantitative lower bound on smooth pools. -/
theorem xing_interval_energy
    (Y L M H K R k:ℕ) (A D:Finset ℕ) (h:ℤ)
    (hY:0<Y) (hk:0<k)
    (hR:(k+1)^(k*2^k)*M≤R^k)
    (hA:∀ m∈A,0<m ∧ Odd m ∧ m*H≤M ∧
       (m:ℤ)<2*h ∧ 2*h+(m:ℤ)<2*(xingOddLCM Y:ℤ) ∧
       (∀ p:ℕ,p.Prime→p∣m→m.factorization p≤1 ∧ p^2≤Y))
    (hpool:∀ m∈A,∀ p:ℕ,p.Prime→Odd p→0<Nat.log p Y→
      ∃ T:Finset ℕ,K≤T.card ∧
        ∀ d∈T,0<d∧Odd d∧¬p∣d∧d*p^(Nat.log p Y-m.factorization p)≤H∧L≤m*d*p^(Nat.log p Y-m.factorization p)∧
          (∀ q:ℕ,q.Prime→q≠p→q∣d→d.factorization q≤1∧q^2≤Y)) :
    let S := ((Finset.range (M+1)).filter fun n=>0<n ∧ L≤n ∧ n∣xingOddLCM Y)
    (A.card:ℚ)*K≤R*(D.card+(H:ℚ)^2*∑ n∈S\D,((2:ℚ)*(xingDist h n).toNat/n)^2) := by
  classical
  dsimp
  let S := (Finset.range (M+1)).filter fun n=>0<n ∧ L≤n ∧ n∣xingOddLCM Y
  have hS:∀ n∈S,0<n∧n∣xingOddLCM Y:=fun n hn=>⟨(Finset.mem_filter.mp hn).2.1,(Finset.mem_filter.mp hn).2.2.2⟩
  have hSM:∀ n∈S,n≤M:=by
    intro n hn
    have := Finset.mem_range.mp (Finset.mem_filter.mp hn).1
    omega
  have hC0:∀ m∈A,∀ q∈xingMaxPowers Y,∃ C:Finset ℕ,
      C⊆S ∧ K≤C.card ∧ ∀ n∈C,0<n∧m∣n∧q∣n∧n≤m*H := by
    intro m hm q hq
    obtain ⟨p,hp,hpo,hle,rfl,hpY⟩ := xing_max_power_witness Y q hY hq
    obtain ⟨hm0,hmo,hmM,_,_,hmf⟩:=hA m hm
    obtain ⟨T,hTK,hT⟩:=hpool m hm p hp hpo hle
    have hme:m.factorization p≤Nat.log p Y:=by
      by_cases hpm:p∣m
      · have hh := (hmf p hp hpm).1
        omega
      · have hh:m.factorization p=0:=by
          by_contra hn
          exact hpm (Nat.dvd_of_factorization_pos hn)
        omega
    obtain ⟨C,hcard,hcar⟩:=xing_carrier_interval_pool Y L M m p (Nat.log p Y) H T hY hm0 hmo hp hpo hme hpY
      (fun q hq _ hqm=>hmf q hq hqm) hT hmM
    refine ⟨C,?_,by omega,?_⟩
    · intro n hn
      obtain ⟨hn0,_,_,_,hnL,hnM,hnd⟩:=hcar n hn
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hn0,hnL,hnd⟩
    · intro n hn
      obtain ⟨hn0,hmn,hqn,hbound,_,_,_⟩:=hcar n hn
      exact ⟨hn0,hmn,hqn,hbound⟩
  have hC:∀ m q:ℕ,∃ C:Finset ℕ,m∈A→q∈xingMaxPowers Y→
      C⊆S ∧ K≤C.card ∧ ∀ n∈C,0<n∧m∣n∧q∣n∧n≤m*H := by
    intro m q
    by_cases hm:m∈A
    · by_cases hq:q∈xingMaxPowers Y
      · obtain ⟨C,hC⟩:=hC0 m hm q hq
        exact ⟨C,fun _ _=>hC⟩
      · exact ⟨∅,fun _ hh=>False.elim (hq hh)⟩
    · exact ⟨∅,fun hh _=>False.elim (hm hh)⟩
  choose C hC using hC
  apply xing_energy_rational_bound S D (xingOddLCM Y) K A.card R H h (xing_odd_lcm_pos Y) hS
  apply xing_count_energy_divisor A S D (xingMaxPowers Y) C (xingOddLCM Y) K R H M k h
  · intro m hm
    have hh:=hA m hm
    exact ⟨hh.1,hh.2.2.2.1,hh.2.2.2.2.1⟩
  · exact xing_actual_cover Y
  · exact fun m hm q hq=>(hC m q hm hq).1
  · exact fun m hm q hq=>(hC m q hm hq).2.1
  · exact fun m hm q hq=>(hC m q hm hq).2.2
  · exact hS
  · exact hk
  · exact hSM
  · exact hR

#print axioms xing_interval_energy
end Erdos287
