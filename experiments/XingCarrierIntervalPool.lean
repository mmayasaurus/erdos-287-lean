import XingConcreteEnergy
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 500000

/-- An actual pool of odd smooth multipliers yields equally many distinct
carriers, all in the same concrete odd LCM and carrying the target power. -/
theorem xing_carrier_interval_pool (Y L M m p e H:ℕ) (D:Finset ℕ)
    (hY:0<Y) (hm:0<m) (hmo:Odd m) (hp:p.Prime) (hpo:Odd p)
    (hme:m.factorization p≤e) (hpe:p^e≤Y)
    (hmf:∀ q:ℕ,q.Prime→q≠p→q∣m→m.factorization q≤1∧q^2≤Y)
    (hD:∀ d∈D,0<d∧Odd d∧¬p∣d∧d*p^(e-m.factorization p)≤H∧L≤m*d*p^(e-m.factorization p)∧
      (∀ q:ℕ,q.Prime→q≠p→q∣d→d.factorization q≤1∧q^2≤Y))
    (hM:m*H≤M) :
    ∃ C:Finset ℕ,C.card=D.card ∧
      ∀ n∈C,0<n∧m∣n∧p^e∣n∧n≤m*H∧L≤n∧n≤M∧n∣xingOddLCM Y := by
  let f:=fun d:ℕ=>m*d*p^(e-m.factorization p)
  have hpow:0<p^(e-m.factorization p):=pow_pos hp.pos _
  have hf:Function.Injective f:=by
    intro a b hab
    dsimp [f] at hab
    have he:=Nat.eq_of_mul_eq_mul_right hpow hab
    exact Nat.eq_of_mul_eq_mul_left hm he
  refine ⟨D.image f,Finset.card_image_of_injective D hf,?_⟩
  intro n hn
  obtain ⟨d,hd,rfl⟩:=Finset.mem_image.mp hn
  obtain ⟨hd0,hdo,hdp,hdH,hdL,hdf⟩:=hD d hd
  have hn0:0<f d:=by dsimp [f]; positivity
  have hfac:=xing_target_carrier_exponent m d p e hm hd0 hp hme hdp
  have hpd:p^e∣f d:=by
    apply (hp.pow_dvd_iff_le_factorization hn0.ne').mpr
    exact le_of_eq hfac.symm
  have hle:f d≤m*H:=by
    dsimp [f]
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ hdH
  have hodd:Odd (f d):= (hmo.mul hdo).mul (hpo.pow)
  have ho:(f d)%2=1:=by obtain ⟨a,ha⟩:=hodd; omega
  have hbound:=xing_target_carrier m d p e Y hm hd0 hp hme hdp hmf hdf hpe hY
  exact ⟨hn0,⟨d*p^(e-m.factorization p),by simp [f,mul_assoc]⟩,hpd,hle,hdL,hle.trans hM,
    xing_odd_lcm_divisible Y _ hn0 ho hbound⟩

#print axioms xing_carrier_interval_pool
end Erdos287
