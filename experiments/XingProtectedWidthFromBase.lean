import XingComplementaryStrict
import XingNoSmallContactTagPrime
import XingCarrierQuotientWidth
open Filter
open scoped Topology BigOperators
namespace Erdos287
set_option maxHeartbeats 500000

/-- The complementary tag supply works with original interval widths
and produces carriers protected against every short ordinary-prime row. -/
theorem xing_protected_width_from_base (D c d:ℕ) (hD:0<D) :
    ∀ᶠ z:ℕ in atTop,∀ Y L M m p e H K:ℕ,
      0<Y→0<m→Odd m→p.Prime→3≤p→m.factorization p≤e→p^e≤Y→
      (∀ q:ℕ,q.Prime→q≠p→q∣m→m.factorization q≤1∧q^2≤Y)→
      ¬3∣m→¬5∣m→¬7∣m→¬11∣m→¬13∣m→¬17∣m→
      17*K+1<L→0<L→L≤m*H→m*H≤M→m*H≤2^c*(m*H-L)→
      let a:=p^(e-m.factorization p)
      let v:=H/a
      0<K→K≤2^(d*(Nat.log 2 z+1))→4*2^c≤v→2^z≤v→v<2^(z+1)→
      2^(2*(z/(Nat.log 2 z+1)+1))≤Y→
      ∃ C:Finset ℕ,2^(z-z/D)≤C.card ∧
        ∀ n∈C,0<n∧m∣n∧p^e∣n∧n≤m*H∧L≤n∧n≤M∧n∣xingOddLCM Y ∧
          ∀ q j:ℕ,q.Prime→0<j→j≤K→n-1≠j*q∧n+1≠j*q := by
  filter_upwards [xing_complementary_strict D (c+1) d hD,eventually_ge_atTop (1:ℕ)] with z hz _
  intro Y L M m p e H K hY hm hmo hp hp3 hme hpe hmf hm3 hm5 hm7 hm11 hm13 hm17 hLK hL hLM hH hw
  dsimp
  intro hK hKb hvbig hvlo hvhi hs
  let a:=p^(e-m.factorization p)
  let u:=(L+m*a-1)/(m*a)
  let v:=H/a
  have ha:0<a:=pow_pos hp.pos _
  have hwidth:=xing_quotient_width L m H a (2^c) hm ha hL hLM (by positivity) hw
  have hh:=xing_quotient_width_absorb u v (2^c) (by positivity) hwidth hvbig
  have hw':v≤2^(c+1)*(v-u):=by rw [pow_succ'];exact hh.2
  obtain ⟨l,r,C,hl,hr,_,_,hcount,hC⟩:=hz Y L M m p e H K hY hm hmo hp hp3 hme hpe hmf hm3 hm5 hm7 hm11 hm13 hm17 hL (hLM.trans hH) hH hK hKb hh.1 hvlo hvhi hw' hs
  refine ⟨C,hcount,?_⟩
  intro n hn
  obtain ⟨hn0,hmn,hpn,hnH,hnL,hnM,hnd,hcontact⟩:=hC n hn
  exact ⟨hn0,hmn,hpn,hnH,hnL,hnM,hnd,xing_complementary_all_short_contacts l r n K hl hr (hLK.trans_le hnL) hcontact⟩

#print axioms xing_protected_width_from_base
end Erdos287
