import XingGeneralTaggedNearFull
import XingCarrierIntervalPool
import XingCarrierRangeTransfer
open Filter
open scoped Topology BigOperators
namespace Erdos287
set_option maxHeartbeats 500000

/-- Near-full tagged multiplier supply transfers to actual carriers
with the original smoothness threshold, avoiding all short ordinary
prime contacts outside the two tag primes. -/
theorem xing_tagged_carrier_near_full_general (p₀ p₁ C D c d:ℕ) (hp₀:p₀.Prime) (hp₁:p₁.Prime) (hne:p₀≠p₁) (ho₀:Odd p₀) (ho₁:Odd p₁) (hc:p₀*p₁≤2^C) (hD:0<D):
    ∀ᶠ z:ℕ in atTop,∀ Y L M m p e H K:ℕ,
      0<Y→0<m→Odd m→p.Prime→3≤p→m.factorization p≤e→p^e≤Y→
      (∀ q:ℕ,q.Prime→q≠p→q∣m→m.factorization q≤1∧q^2≤Y)→
      0<L→L≤M→m*H≤M→
      let a:=p^(e-m.factorization p)
      let u:=(L+m*a-1)/(m*a)
      let v:=H/a
      ¬p₀∣m*a→¬p₁∣m*a→0<K→K≤2^(d*(Nat.log 2 z+1))→
      u≤v→2^z≤v→v<2^(z+1)→v≤2^c*(v-u)→
      2^(2*(z/(Nat.log 2 z+1)+1))≤Y→
      ∃ C:Finset ℕ,2^(z-z/D)≤C.card ∧
        ∀ n∈C,0<n∧m∣n∧p^e∣n∧n≤m*H∧L≤n∧n≤M∧n∣xingOddLCM Y ∧
          ∀ q j:ℕ,q.Prime→q≠p₀→q≠p₁→0<j→j≤K→n-1≠j*q∧n+1≠j*q := by
  filter_upwards [xing_tagged_near_full_general p₀ p₁ C D c d hp₀ hp₁ hne ho₀ ho₁ hc hD,eventually_ge_atTop (1:ℕ)] with z hz _
  intro Y L M m p e H K hY hm hmo hp hp3 hme hpe hmf hL hLM hH
  dsimp
  let a:=p^(e-m.factorization p)
  let u:=(L+m*a-1)/(m*a)
  let v:=H/a
  intro ha3 ha5 hK hKb huv hvlo hvhi hw hs
  have ha:0<a:=pow_pos hp.pos _
  have hu:0<u:=Nat.div_pos (by omega) (mul_pos hm ha)
  obtain ⟨l,t,T,hl,ht,hcount,hT,hprime⟩:=hz v u p (m*a) K hp hp3 (mul_pos hm ha) ha3 ha5 hK hKb hu huv hvlo hvhi hw
  have hpo:Odd p:=by
    rcases hp.eq_two_or_odd with h|h
    · subst p;omega
    · exact Nat.odd_iff.mpr h
  let C:=T.image (fun d=>m*a*d)
  have hcard:C.card=T.card:=Finset.card_image_of_injective _ (fun i j h=>Nat.eq_of_mul_eq_mul_left (mul_pos hm ha) h)
  refine ⟨C,by rw [hcard];exact hcount,?_⟩
  intro n hn
  obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hn
  obtain ⟨hx0,hxo,hxp,hxu,hxv,hxf,hxl,hxt⟩:=hT x hx
  have hrange:=xing_carrier_range_transfer L M m p e H hm hp hL hLM hH x (Finset.mem_Icc.mpr ⟨hxu,hxv⟩)
  have hdf:∀ q:ℕ,q.Prime→q≠p→q∣x→x.factorization q≤1∧q^2≤Y:=by
    intro q hq hqp hqx
    exact ⟨(hxf q hq hqx).1,xing_variable_square_threshold z Y hs q (hxf q hq hqx).2⟩
  have hbounded:=xing_target_carrier m x p e Y hm hx0 hp hme hxp hmf hdf hpe hY
  have he:m*a*x=m*x*p^(e-m.factorization p):=by dsimp [a];ring
  have hn0:0<m*a*x:=by positivity
  have hnodd:Odd (m*a*x):=(hmo.mul hpo.pow).mul hxo
  have hpd:p^e∣m*a*x:=by
    apply (hp.pow_dvd_iff_le_factorization hn0.ne').mpr
    rw [he,xing_target_carrier_exponent m x p e hm hx0 hp hme hxp]
  have hgrid:m*a*x∣xingOddLCM Y:=by
    apply xing_odd_lcm_divisible Y _ hn0 (Nat.odd_iff.mp hnodd)
    rw [he];exact hbounded
  have hupper:m*a*x≤m*H:=by
    rw [he,mul_assoc]
    exact Nat.mul_le_mul_left m hrange.2.1
  refine ⟨hn0,⟨a*x,by ring⟩,hpd,hupper,by simpa [he] using hrange.2.2.1,hupper.trans hH,hgrid,?_⟩
  intro q j hq hq3 hq5 hj hjK
  obtain ⟨hcL,hcR⟩:=hprime q hq hq3 hq5
  exact xing_double_tag_contact_free (m*a*x) l t K q j hl ht hj hjK hcL hcR hxl hxt

#print axioms xing_tagged_carrier_near_full_general
end Erdos287
