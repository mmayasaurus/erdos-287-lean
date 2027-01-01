import XingCarrierScaleWindow
open Filter
open scoped Topology BigOperators
namespace Erdos287
set_option maxHeartbeats 500000

/-- A single global scale window now supplies every prime-power carrier
row with an explicit uniform lower count, including forbidden sites. -/
theorem xing_carrier_global_uniform (D c:ℕ) (hD:0<D) :
    ∃ Z0:ℕ,∀ h y Y L M m p e H K:ℕ,∀ B:Finset ℕ,
      y≤h→Z0≤h-y→2^h≤H→H<2^(h+1)→
      0<Y→0<m→Odd m→p.Prime→3≤p→m.factorization p≤e→p^e≤Y→
      (∀ q:ℕ,q.Prime→q≠p→q∣m→m.factorization q≤1∧q^2≤Y)→
      0<L→L≤m*H→m*H≤M→m*H≤2^c*(m*H-L)→
      p^(e-m.factorization p)≤2^y→4*2^c≤2^(h-y)→
      (∀ z, h-y≤z→z≤h→2^(2*(z/(Nat.log 2 z+1)+1))≤Y)→
      K+B.card≤2^((h-y)-h/D)→
      ∃ C:Finset ℕ,K≤C.card ∧ Disjoint C B ∧
        ∀ n∈C,0<n∧m∣n∧p^e∣n∧n≤m*H∧L≤n∧n≤M∧n∣xingOddLCM Y := by
  obtain ⟨Z0,hZ0⟩:=eventually_atTop.mp (xing_carrier_width_from_base D c hD)
  refine ⟨Z0,?_⟩
  intro h y Y L M m p e H K B hy hlarge hHlo hHhi hY hm hmo hp hp3 hme hpe hmf hL hLM hH hw hA hvbig hs hKB
  obtain ⟨z,hzlo,hzhi,hvlo,hvhi⟩:=xing_carrier_scale_window h y H (p^(e-m.factorization p)) (pow_pos hp.pos _) hHlo hHhi hA hy
  have hqbig:4*2^c≤H/p^(e-m.factorization p):=
    hvbig.trans ((Nat.pow_le_pow_right (by decide) hzlo).trans hvlo)
  have hbudget:K+B.card≤2^(z-z/D):=hKB.trans (Nat.pow_le_pow_right (by decide) (by
    have hd:z/D≤h/D:=Nat.div_le_div_right hzhi
    omega))
  exact hZ0 z (hlarge.trans hzlo) Y L M m p e H K B hY hm hmo hp hp3 hme hpe hmf hL hLM hH hw hqbig hvlo hvhi (hs z hzlo hzhi) hbudget

#print axioms xing_carrier_global_uniform
end Erdos287
