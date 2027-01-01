import XingCarrierRangeTransfer
open Filter
open scoped Topology BigOperators
namespace Erdos287
set_option maxHeartbeats 500000

/-- The variable multiplier supply yields actual distinct carriers meeting
the target prime power and the original interval, under only the displayed
scale and relative-width conditions for the quotient interval. -/
theorem xing_variable_carrier_actual (D c:ℕ) (hD:0<D) :
    ∀ᶠ z:ℕ in atTop,∀ Y L M m p e H:ℕ,
      0<Y→0<m→Odd m→p.Prime→3≤p→m.factorization p≤e→p^e≤Y→
      (∀ q:ℕ,q.Prime→q≠p→q∣m→m.factorization q≤1∧q^2≤Y)→
      0<L→L≤M→m*H≤M→
      let a:=p^(e-m.factorization p)
      let u:=(L+m*a-1)/(m*a)
      let v:=H/a
      u≤v→2^z≤v→v<2^(z+1)→v≤2^c*(v-u)→
      2^(2*(z/(Nat.log 2 z+1)+1))≤Y→
      ∃ C:Finset ℕ,2^(z-z/D)≤C.card ∧
        ∀ n∈C,0<n∧m∣n∧p^e∣n∧n≤m*H∧L≤n∧n≤M∧n∣xingOddLCM Y := by
  filter_upwards [xing_variable_carrier_multiplier D c hD,eventually_ge_atTop (1:ℕ)] with z hz hpos
  intro Y L M m p e H hY hm hmo hp hp3 hme hpe hmf hL hLM hH
  dsimp
  let a:=p^(e-m.factorization p)
  let u:=(L+m*a-1)/(m*a)
  let v:=H/a
  intro huv hvlo hvhi hw hs
  have ha:0<a:=pow_pos hp.pos _
  have hu:0<u:=Nat.div_pos (by omega) (mul_pos hm ha)
  obtain ⟨T,hTcount,hT⟩:=hz Y v u p hp hp3 hu huv hvlo hvhi hw hs
  have hpo:Odd p:=by
    rcases hp.eq_two_or_odd with h|h
    · omega
    · exact Nat.odd_iff.mpr h
  have hT':∀ d∈T,0<d∧Odd d∧¬p∣d∧d*p^(e-m.factorization p)≤H∧
    L≤m*d*p^(e-m.factorization p)∧(∀ q:ℕ,q.Prime→q≠p→q∣d→d.factorization q≤1∧q^2≤Y):=by
    intro d hd
    obtain ⟨hd0,hdo,hdq,hdlo,hdhi,hdf⟩:=hT d hd
    have hh:=xing_carrier_range_transfer L M m p e H hm hp hL hLM hH d (Finset.mem_Icc.mpr ⟨hdlo,hdhi⟩)
    exact ⟨hd0,hdo,hdq,hh.2.1,hh.2.2.1,fun q hq _ hqd=>hdf q hq hqd⟩
  obtain ⟨C,hcard,hC⟩:=xing_carrier_interval_pool Y L M m p e H T hY hm hmo hp hpo hme hpe hmf hT' hH
  exact ⟨C,by rw [hcard];exact hTcount,hC⟩

#print axioms xing_variable_carrier_actual
end Erdos287
