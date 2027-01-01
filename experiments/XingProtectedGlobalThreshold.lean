import XingProtectedGlobalUniform
import XingGlobalThresholdUniform
open Filter
open scoped Topology BigOperators
namespace Erdos287
set_option maxHeartbeats 500000

theorem xing_protected_global_threshold (D c d:ℕ) (hD:0<D) :
    ∃ Z0:ℕ,∀ h y w t Y L M m p e H K J:ℕ,
      y≤h→Z0≤h-y→2^h≤H→H<2^(h+1)→
      0<w→w≤Nat.log 2 (h-y)+1→2*(h/w+1)≤t→2^t≤Y→
      0<Y→0<m→Odd m→p.Prime→3≤p→m.factorization p≤e→p^e≤Y→
      (∀ q:ℕ,q.Prime→q≠p→q∣m→m.factorization q≤1∧q^2≤Y)→
      ¬3∣m→¬5∣m→¬7∣m→¬11∣m→¬13∣m→¬17∣m→
      17*J+1<L→0<L→L≤m*H→m*H≤M→m*H≤2^c*(m*H-L)→
      p^(e-m.factorization p)≤2^y→4*2^c≤2^(h-y)→
      0<J→J≤2^(d*(Nat.log 2 (h-y)+1))→K≤2^((h-y)-h/D)→
      ∃ C:Finset ℕ,K≤C.card∧
        ∀ n∈C,0<n∧m∣n∧p^e∣n∧n≤m*H∧L≤n∧n≤M∧n∣xingOddLCM Y ∧
          ∀ q j:ℕ,q.Prime→0<j→j≤J→n-1≠j*q∧n+1≠j*q := by
  obtain ⟨Z0,hZ0⟩:=xing_protected_global_uniform D c d hD
  refine ⟨Z0,?_⟩
  intro h y w t Y L M m p e H K J hy hlarge hHlo hHhi hw hlog ht hTY hY hm hmo hp hp3 hme hpe hmf hm3 hm5 hm7 hm11 hm13 hm17 hLJ hL hLM hH hwidth hA hvbig hJ hJb hK
  exact hZ0 h y Y L M m p e H K J hy hlarge hHlo hHhi hY hm hmo hp hp3 hme hpe hmf hm3 hm5 hm7 hm11 hm13 hm17 hLJ hL hLM hH hwidth hA hvbig hJ hJb
    (xing_global_threshold_uniform h y w t Y hw hlog ht hTY) hK

#print axioms xing_protected_global_threshold
end Erdos287
