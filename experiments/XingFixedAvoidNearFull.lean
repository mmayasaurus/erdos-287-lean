import XingFixedAvoidLogSupply
import XingEventualLoss
open Filter
open scoped Topology BigOperators
namespace Erdos287
set_option maxHeartbeats 500000

theorem xing_fixed_avoid_near_full (D B c E:ℕ) (hD:0<D) (hDB:D≤2^B) (hE:0<E):
    ∀ᶠ z:ℕ in atTop,∀ Z X:ℕ,0<X→X≤Z→2^z≤Z→Z<2^(z+1)→Z≤2^c*(Z-X)→
      ∃ S:Finset ℕ,2^(z-z/E)≤S.card ∧
      ∀ n∈S,0<n∧Odd n∧n.Coprime D∧X≤n∧n≤Z∧
        (∀ p:ℕ,p.Prime→p∣n→n.factorization p≤1∧p≤2^(z/(Nat.log 2 z+1)+1)) := by
  filter_upwards [xing_fixed_avoid_log_supply D B c hD hDB,xing_eventual_loss E hE] with z hs hl
  intro Z X hX hXZ hlo hhi hw
  obtain ⟨S,hS,hprop⟩:=hs Z X hX hXZ hlo hhi hw
  let r:=Nat.log 2 z+1
  have hh:=(hl (z/r) (by rfl)).2
  have hle:z/r+(2*r+5)*r≤z/E:=(Nat.le_div_iff_mul_le hE).mpr (by simpa [r,mul_comm] using hh)
  exact ⟨S,(Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left hle z)).trans hS,hprop⟩

#print axioms xing_fixed_avoid_near_full
end Erdos287
