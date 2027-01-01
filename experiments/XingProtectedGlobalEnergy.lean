import XingProtectedGlobalThreshold
import XingGlobalCarrierEnergy
open Filter
open scoped Topology BigOperators
namespace Erdos287
open Classical
noncomputable local instance (p : Prop) : Decidable p := Classical.propDecidable p
set_option maxHeartbeats 500000

/-- The global row supply feeds the rational phase-energy estimate.
Deletion is charged globally, not separately against every carrier pool. -/
theorem xing_protected_global_energy (D c d:ℕ) (hD:0<D) :
    ∃ Z0:ℕ,∀ h y w t Y L M H K R k J:ℕ,∀ A B:Finset ℕ,∀ f:ℤ,
      y≤h→Z0≤h-y→2^h≤H→H<2^(h+1)→
      0<w→w≤Nat.log 2 (h-y)+1→2*(h/w+1)≤t→2^t≤Y→
      0<Y→Y≤2^y→17*J+1<L→0<L→0<J→J≤2^(d*(Nat.log 2 (h-y)+1))→4*2^c≤2^(h-y)→K≤2^((h-y)-h/D)→
      0<k→(k+1)^(k*2^k)*M≤R^k→
      (∀ m∈A,0<m∧Odd m∧L≤m*H∧m*H≤M∧m*H≤2^c*(m*H-L)∧
         (m:ℤ)<2*f∧2*f+(m:ℤ)<2*(xingOddLCM Y:ℤ)∧
         (∀ p:ℕ,p.Prime→p∣m→m.factorization p≤1∧p^2≤Y)∧¬3∣m∧¬5∣m∧¬7∣m∧¬11∣m∧¬13∣m∧¬17∣m) →
      let S:Finset ℕ:=(Finset.Icc L M).filter fun n=>0<n∧n∣xingOddLCM Y∧∀ q j:ℕ,q.Prime→0<j→j≤J→n-1≠j*q∧n+1≠j*q
      (A.card:ℚ)*K≤R*(B.card+(H:ℚ)^2*∑ n∈S\B,((2:ℚ)*(xingDist f n).toNat/n)^2) := by
  classical
  obtain ⟨Z0,hZ0⟩:=xing_protected_global_threshold D c d hD
  refine ⟨Z0,?_⟩
  intro h y w t Y L M H K R k J A B f hy hZ hHlo hHhi hw hlog ht hTY hY hYy hLJ hL hJ hJb hvbig hK hk hR hA
  dsimp
  let S:Finset ℕ:=(Finset.Icc L M).filter fun n=>0<n∧n∣xingOddLCM Y∧∀ q j:ℕ,q.Prime→0<j→j≤J→n-1≠j*q∧n+1≠j*q
  have hS:∀ n∈S,0<n∧n∣xingOddLCM Y:=fun n hn=>⟨(Finset.mem_filter.mp hn).2.1,(Finset.mem_filter.mp hn).2.2.1⟩
  have hSM:∀ n∈S,n≤M:=fun n hn=>(Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2
  have hex:∀ m q:ℕ,∃ C:Finset ℕ,m∈A→q∈xingMaxPowers Y→
      C⊆S∧K≤C.card∧∀ n∈C,0<n∧m∣n∧q∣n∧n≤m*H:=by
    intro m q
    by_cases hm:m∈A
    · by_cases hq:q∈xingMaxPowers Y
      · obtain ⟨p,hp,hpo,he,rfl,hpY⟩:=xing_max_power_witness Y q hY hq
        obtain ⟨hm0,hmo,hmL,hmM,hmw,hmf,hfM,hmprime,hm3,hm5,hm7,hm11,hm13,hm17⟩:=hA m hm
        have hp3:3≤p:=by
          obtain ⟨a,ha⟩:=hpo
          have :=hp.two_le
          omega
        have hme:m.factorization p≤Nat.log p Y:=by
          by_cases hpm:p∣m
          · have :=(hmprime p hp hpm).1
            omega
          · have hh:m.factorization p=0:=by
              by_contra hn
              exact hpm (Nat.dvd_of_factorization_pos hn)
            omega
        have hA':p^(Nat.log p Y-m.factorization p)≤2^y:=
          ((Nat.pow_le_pow_right hp.pos (Nat.sub_le _ _)).trans hpY).trans hYy
        obtain ⟨C,hCC,hC⟩:=hZ0 h y w t Y L M m p (Nat.log p Y) H K J hy hZ hHlo hHhi hw hlog ht hTY hY hm0 hmo hp hp3 hme hpY
          (fun q hq _ hqm=>hmprime q hq hqm) hm3 hm5 hm7 hm11 hm13 hm17 hLJ hL hmL hmM hmw hA' hvbig hJ hJb hK
        refine ⟨C,fun _ _=>⟨?_,hCC,?_⟩⟩
        · intro n hn
          obtain ⟨hn0,_,_,_,hnL,hnM,hnd,hcontact⟩:=hC n hn
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hnL,hnM⟩,hn0,hnd,hcontact⟩
        · intro n hn
          obtain ⟨hn0,hmn,hqn,hnh,_,_,_,_⟩:=hC n hn
          exact ⟨hn0,hmn,hqn,hnh⟩
      · exact ⟨∅,fun _ hh=>False.elim (hq hh)⟩
    · exact ⟨∅,fun hh _=>False.elim (hm hh)⟩
  choose C hC using hex
  apply xing_energy_rational_bound S B (xingOddLCM Y) K A.card R H f (xing_odd_lcm_pos Y) hS
  apply xing_count_energy_divisor A S B (xingMaxPowers Y) C (xingOddLCM Y) K R H M k f
  · intro m hm
    have hh:=hA m hm
    exact ⟨hh.1,hh.2.2.2.2.2.1,hh.2.2.2.2.2.2.1⟩
  · exact xing_actual_cover Y
  · exact fun m hm q hq=>(hC m q hm hq).1
  · exact fun m hm q hq=>(hC m q hm hq).2.1
  · exact fun m hm q hq=>(hC m q hm hq).2.2
  · exact hS
  · exact hk
  · exact hSM
  · exact hR

#print axioms xing_protected_global_energy
end Erdos287
