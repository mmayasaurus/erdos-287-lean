import XingVariableCardinality
open scoped BigOperators
open Filter
open scoped Topology
namespace Erdos287
set_option maxHeartbeats 500000

/-- The carrier's two squarefree factors may overlap; controlling their
prime factors up to sqrt Y gives the needed bounded prime powers. -/
theorem xing_variable_square_threshold (z Y:ℕ)
    (hY:2^(2*(z/(Nat.log 2 z+1)+1))≤Y) :
    ∀ p:ℕ,p≤2^(z/(Nat.log 2 z+1)+1)→p^2≤Y := by
  intro p hp
  have he:(2^(z/(Nat.log 2 z+1)+1):ℕ)^2=2^(2*(z/(Nat.log 2 z+1)+1)):=by
    rw [←pow_mul,Nat.mul_comm]
  exact (Nat.pow_le_pow_left hp 2).trans (he.le.trans hY)

/-- Transfer the variable smooth-number supply to the multiplier pool
for a target prime power. The ceiling condition is explicit. -/
theorem xing_variable_carrier_multiplier (D c:ℕ) (hD:0<D) :
    ∀ᶠ z:ℕ in atTop,∀ Y Z X q:ℕ,q.Prime→3≤q→0<X→X≤Z→
      2^z≤Z→Z<2^(z+1)→Z≤2^c*(Z-X)→
      2^(2*(z/(Nat.log 2 z+1)+1))≤Y→
      ∃ S:Finset ℕ,2^(z-z/D)≤S.card ∧
        ∀ n∈S,0<n∧Odd n∧¬q∣n∧X≤n∧n≤Z∧
          (∀ p:ℕ,p.Prime→p∣n→n.factorization p≤1∧p^2≤Y) := by
  filter_upwards [xing_variable_near_full_supply D c hD,eventually_ge_atTop (1:ℕ)] with z hz hpos
  intro Y Z X q hq hq3 hX hXZ hlo hhi hw hY
  obtain ⟨S,hcount,hS⟩:=hz Z X q hq hq3 hX hXZ hlo hhi hw
  refine ⟨S,hcount,?_⟩
  intro n hn
  obtain ⟨hn0,hno,hnq,hnlo,hnhi,hf⟩:=hS n hn
  exact ⟨hn0,hno,hnq,hnlo,hnhi,fun p hp hpn=>⟨(hf p hp hpn).1,
    xing_variable_square_threshold z Y hY p (hf p hp hpn).2⟩⟩

#print axioms xing_variable_square_threshold
#print axioms xing_variable_carrier_multiplier
end Erdos287
