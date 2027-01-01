import XingComplementaryUniform
open Filter
open scoped Topology BigOperators
namespace Erdos287
set_option maxHeartbeats 500000

/-- For every target prime and one specified contact prime, a pair
of tags can protect the carrier against that contact as well as all
other non-tag primes, without losing the near-full exponent. -/
theorem xing_complementary_uniform_contact (D c d:ℕ) (hD:0<D):
    ∀ᶠ z:ℕ in atTop,∀ Y L M m p e H K q₀:ℕ,
      0<Y→0<m→Odd m→p.Prime→3≤p→m.factorization p≤e→p^e≤Y→
      (∀ q:ℕ,q.Prime→q≠p→q∣m→m.factorization q≤1∧q^2≤Y)→
      ¬3∣m→¬5∣m→¬7∣m→¬11∣m→¬13∣m→¬17∣m→
      0<L→L≤M→m*H≤M→
      let a:=p^(e-m.factorization p)
      let u:=(L+m*a-1)/(m*a)
      let v:=H/a
      0<K→K≤2^(d*(Nat.log 2 z+1))→
      u≤v→2^z≤v→v<2^(z+1)→v≤2^c*(v-u)→
      2^(2*(z/(Nat.log 2 z+1)+1))≤Y→
      ∃ l r:ℕ,∃ C:Finset ℕ,l≠p∧r≠p∧l≠q₀∧r≠q₀∧2^(z-z/D)≤C.card ∧
        ∀ n∈C,0<n∧m∣n∧p^e∣n∧n≤m*H∧L≤n∧n≤M∧n∣xingOddLCM Y ∧
          ∀ q j:ℕ,q.Prime→q≠l→q≠r→0<j→j≤K→n-1≠j*q∧n+1≠j*q := by
  filter_upwards [xing_tagged_carrier_near_full_general 3 5 8 D c d (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hD,
    xing_tagged_carrier_near_full_general 7 11 8 D c d (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hD,
    xing_tagged_carrier_near_full_general 13 17 8 D c d (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hD] with z h35 h711 h1317
  intro Y L M m p e H K q₀ hY hm hmo hp hp3 hme hpe hmf hm3 hm5 hm7 hm11 hm13 hm17 hL hLM hH
  dsimp
  let a:=p^(e-m.factorization p)
  intro hK hKb huv hvlo hvhi hw hs
  obtain ⟨l,r,hl,hr,hlo,hro,hne,hprod,hlp,hrp,hlq,hrq,hpair⟩:=xing_three_tag_pair_choice p q₀
  have hlm:¬l∣m:=by rcases hpair with h|h|h <;> rw [h.1] <;> assumption
  have hrm:¬r∣m:=by rcases hpair with h|h|h <;> rw [h.2] <;> assumption
  have hla:¬l∣m*a:=by
    intro h
    rcases hl.dvd_mul.mp h with h|h
    · exact hlm h
    · have hh:l∣p:=hl.dvd_of_dvd_pow h
      exact hlp ((Nat.prime_dvd_prime_iff_eq hl hp).mp hh)
  have hra:¬r∣m*a:=by
    intro h
    rcases hr.dvd_mul.mp h with h|h
    · exact hrm h
    · have hh:r∣p:=hr.dvd_of_dvd_pow h
      exact hrp ((Nat.prime_dvd_prime_iff_eq hr hp).mp hh)
  rcases hpair with h|h|h
  · obtain ⟨rfl,rfl⟩:=h
    obtain ⟨C,hcount,hC⟩:=h35 Y L M m p e H K hY hm hmo hp hp3 hme hpe hmf hL hLM hH hla hra hK hKb huv hvlo hvhi hw hs
    exact ⟨3,5,C,hlp,hrp,hlq,hrq,hcount,hC⟩
  · obtain ⟨rfl,rfl⟩:=h
    obtain ⟨C,hcount,hC⟩:=h711 Y L M m p e H K hY hm hmo hp hp3 hme hpe hmf hL hLM hH hla hra hK hKb huv hvlo hvhi hw hs
    exact ⟨7,11,C,hlp,hrp,hlq,hrq,hcount,hC⟩
  · obtain ⟨rfl,rfl⟩:=h
    obtain ⟨C,hcount,hC⟩:=h1317 Y L M m p e H K hY hm hmo hp hp3 hme hpe hmf hL hLM hH hla hra hK hKb huv hvlo hvhi hw hs
    exact ⟨13,17,C,hlp,hrp,hlq,hrq,hcount,hC⟩

#print axioms xing_complementary_uniform_contact
end Erdos287
