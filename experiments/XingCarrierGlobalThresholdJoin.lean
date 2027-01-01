import XingGlobalThresholdUniform
open Filter
open scoped Topology BigOperators
namespace Erdos287
set_option maxHeartbeats 500000

/-- The entire row supply depends on global binary scale parameters and
a single threshold inequality, not a separate hypothesis for each row. -/
theorem xing_carrier_global_threshold_join (D c:ℕ) (hD:0<D) :
    ∃ Z0:ℕ,∀ h y w t Y L M m p e H K:ℕ,∀ B:Finset ℕ,
      y≤h→Z0≤h-y→2^h≤H→H<2^(h+1)→
      0<w→w≤Nat.log 2 (h-y)+1→2*(h/w+1)≤t→2^t≤Y→
      0<Y→0<m→Odd m→p.Prime→3≤p→m.factorization p≤e→p^e≤Y→
      (∀ q:ℕ,q.Prime→q≠p→q∣m→m.factorization q≤1∧q^2≤Y)→
      0<L→L≤m*H→m*H≤M→m*H≤2^c*(m*H-L)→
      p^(e-m.factorization p)≤2^y→4*2^c≤2^(h-y)→
      K+B.card≤2^((h-y)-h/D)→
      ∃ C:Finset ℕ,K≤C.card ∧ Disjoint C B ∧
        ∀ n∈C,0<n∧m∣n∧p^e∣n∧n≤m*H∧L≤n∧n≤M∧n∣xingOddLCM Y := by
  obtain ⟨Z0,hZ0⟩:=xing_carrier_global_uniform D c hD
  refine ⟨Z0,?_⟩
  intro h y w t Y L M m p e H K B hy hlarge hHlo hHhi hw hlog ht hTY hY hm hmo hp hp3 hme hpe hmf hL hLM hH hwidth hA hvbig hKB
  exact hZ0 h y Y L M m p e H K B hy hlarge hHlo hHhi hY hm hmo hp hp3 hme hpe hmf hL hLM hH hwidth hA hvbig
    (xing_global_threshold_uniform h y w t Y hw hlog ht hTY) hKB

#print axioms xing_carrier_global_threshold_join
end Erdos287
