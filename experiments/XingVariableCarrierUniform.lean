import XingUniformCarrierDeletion
open Filter
open scoped Topology BigOperators
namespace Erdos287
set_option maxHeartbeats 500000

/-- Actual variable-smooth carriers remain available even after removing
an arbitrary forbidden set, given an explicit surplus count. -/
theorem xing_variable_carrier_uniform (D c:ℕ) (hD:0<D) :
    ∀ᶠ z:ℕ in atTop,∀ Y L M m p e H K:ℕ,∀ B:Finset ℕ,
      0<Y→0<m→Odd m→p.Prime→3≤p→m.factorization p≤e→p^e≤Y→
      (∀ q:ℕ,q.Prime→q≠p→q∣m→m.factorization q≤1∧q^2≤Y)→
      0<L→L≤M→m*H≤M→
      let a:=p^(e-m.factorization p)
      let u:=(L+m*a-1)/(m*a)
      let v:=H/a
      u≤v→2^z≤v→v<2^(z+1)→v≤2^c*(v-u)→
      2^(2*(z/(Nat.log 2 z+1)+1))≤Y→K+B.card≤2^(z-z/D)→
      ∃ C:Finset ℕ,K≤C.card ∧ Disjoint C B ∧
        ∀ n∈C,0<n∧m∣n∧p^e∣n∧n≤m*H∧L≤n∧n≤M∧n∣xingOddLCM Y := by
  filter_upwards [xing_variable_carrier_actual D c hD,eventually_ge_atTop (1:ℕ)] with z hz _
  intro Y L M m p e H K B hY hm hmo hp hp3 hme hpe hmf hL hLM hH
  dsimp
  intro huv hvlo hvhi hw hs hKB
  obtain ⟨C,hCcount,hC⟩:=hz Y L M m p e H hY hm hmo hp hp3 hme hpe hmf hL hLM hH huv hvlo hvhi hw hs
  obtain ⟨hcount,hprop⟩:=xing_carrier_deletion_supply C B Y L M m p e H K (hKB.trans hCcount) hC
  exact ⟨C\B,hcount,by apply Finset.disjoint_left.mpr; intro x hx hb; exact (Finset.mem_sdiff.mp hx).2 hb,hprop⟩

#print axioms xing_variable_carrier_uniform
end Erdos287
