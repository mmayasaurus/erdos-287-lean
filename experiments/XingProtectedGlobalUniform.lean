import XingProtectedWidthFromBase
import XingCarrierScaleWindow
open Filter
open scoped Topology BigOperators
namespace Erdos287
set_option maxHeartbeats 500000

/-- A shared scale window guarantees a protected supply for every
row, with the same original exponent. Short contact budget J is
separate from the required row count K. -/
theorem xing_protected_global_uniform (D c d:ℕ) (hD:0<D) :
    ∃ Z0:ℕ,∀ h y Y L M m p e H K J:ℕ,
      y≤h→Z0≤h-y→2^h≤H→H<2^(h+1)→
      0<Y→0<m→Odd m→p.Prime→3≤p→m.factorization p≤e→p^e≤Y→
      (∀ q:ℕ,q.Prime→q≠p→q∣m→m.factorization q≤1∧q^2≤Y)→
      ¬3∣m→¬5∣m→¬7∣m→¬11∣m→¬13∣m→¬17∣m→
      17*J+1<L→0<L→L≤m*H→m*H≤M→m*H≤2^c*(m*H-L)→
      p^(e-m.factorization p)≤2^y→4*2^c≤2^(h-y)→
      0<J→J≤2^(d*(Nat.log 2 (h-y)+1))→
      (∀ z,h-y≤z→z≤h→2^(2*(z/(Nat.log 2 z+1)+1))≤Y)→
      K≤2^((h-y)-h/D)→
      ∃ C:Finset ℕ,K≤C.card∧
        ∀ n∈C,0<n∧m∣n∧p^e∣n∧n≤m*H∧L≤n∧n≤M∧n∣xingOddLCM Y ∧
          ∀ q j:ℕ,q.Prime→0<j→j≤J→n-1≠j*q∧n+1≠j*q := by
  obtain ⟨Z0,hZ0⟩:=eventually_atTop.mp (xing_protected_width_from_base D c d hD)
  refine ⟨Z0,?_⟩
  intro h y Y L M m p e H K J hy hlarge hHlo hHhi hY hm hmo hp hp3 hme hpe hmf hm3 hm5 hm7 hm11 hm13 hm17 hLJ hL hLM hH hw hA hvbig hJ hJb hs hK
  obtain ⟨z,hzlo,hzhi,hvlo,hvhi⟩:=xing_carrier_scale_window h y H (p^(e-m.factorization p)) (pow_pos hp.pos _) hHlo hHhi hA hy
  have hqbig:4*2^c≤H/p^(e-m.factorization p):=hvbig.trans ((Nat.pow_le_pow_right (by decide) hzlo).trans hvlo)
  have hbudget:K≤2^(z-z/D):=hK.trans (Nat.pow_le_pow_right (by decide) (by have hd:z/D≤h/D:=Nat.div_le_div_right hzhi;omega))
  have hJb':J≤2^(d*(Nat.log 2 z+1)):=hJb.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.log_mono_right hzlo) 1)))
  obtain ⟨C,hC,hprop⟩:=hZ0 z (hlarge.trans hzlo) Y L M m p e H J hY hm hmo hp hp3 hme hpe hmf hm3 hm5 hm7 hm11 hm13 hm17 hLJ hL hLM hH hw hJ hJb' hqbig hvlo hvhi (hs z hzlo hzhi)
  exact ⟨C,hbudget.trans hC,hprop⟩

#print axioms xing_protected_global_uniform
end Erdos287
