import XingCarrierQuotientWidth
open Filter
open scoped Topology BigOperators
namespace Erdos287
set_option maxHeartbeats 500000

/-- Supply theorem in terms of the original interval width, rather than
an assumed relative width of each quotient multiplier interval. -/
theorem xing_carrier_width_from_base (D c:ℕ) (hD:0<D) :
    ∀ᶠ z:ℕ in atTop,∀ Y L M m p e H K:ℕ,∀ B:Finset ℕ,
      0<Y→0<m→Odd m→p.Prime→3≤p→m.factorization p≤e→p^e≤Y→
      (∀ q:ℕ,q.Prime→q≠p→q∣m→m.factorization q≤1∧q^2≤Y)→
      0<L→L≤m*H→m*H≤M→m*H≤2^c*(m*H-L)→
      let a:=p^(e-m.factorization p)
      let v:=H/a
      4*2^c≤v→2^z≤v→v<2^(z+1)→
      2^(2*(z/(Nat.log 2 z+1)+1))≤Y→K+B.card≤2^(z-z/D)→
      ∃ C:Finset ℕ,K≤C.card ∧ Disjoint C B ∧
        ∀ n∈C,0<n∧m∣n∧p^e∣n∧n≤m*H∧L≤n∧n≤M∧n∣xingOddLCM Y := by
  filter_upwards [xing_variable_carrier_uniform D (c+1) hD,eventually_ge_atTop (1:ℕ)] with z hz _
  intro Y L M m p e H K B hY hm hmo hp hp3 hme hpe hmf hL hLM hH hw
  dsimp
  intro hvbig hvlo hvhi hs hKB
  let a:=p^(e-m.factorization p)
  let u:=(L+m*a-1)/(m*a)
  let v:=H/a
  have ha:0<a:=pow_pos hp.pos _
  have hwidth:=xing_quotient_width L m H a (2^c) hm ha hL hLM (by positivity) hw
  have hh:=xing_quotient_width_absorb u v (2^c) (by positivity) hwidth hvbig
  have hw':v≤2^(c+1)*(v-u):=by rw [pow_succ'];exact hh.2
  exact hz Y L M m p e H K B hY hm hmo hp hp3 hme hpe hmf hL (hLM.trans hH) hH hh.1 hvlo hvhi hw' hs hKB

#print axioms xing_carrier_width_from_base
end Erdos287
