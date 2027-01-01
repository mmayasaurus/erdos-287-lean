import XingTaggedLogSupply
import XingEventualLoss
open Filter
open scoped Topology BigOperators
namespace Erdos287
set_option maxHeartbeats 500000

/-- Uniform near-full cardinality under polynomial short-contact
budgets, with the original shrinking smoothness cutoff. -/
theorem xing_tagged_near_full (D c d:ℕ) (hD:0<D):
    ∀ᶠ z:ℕ in atTop,∀ Z X q A K:ℕ,q.Prime→3≤q→0<A→¬3∣A→¬5∣A→
      0<K→K≤2^(d*(Nat.log 2 z+1))→0<X→X≤Z→2^z≤Z→Z<2^(z+1)→Z≤2^c*(Z-X)→
      ∃ L R:ℕ,∃ S:Finset ℕ,K<L∧K<R∧2^(z-z/D)≤S.card ∧
      (∀ n∈S,0<n∧Odd n∧¬q∣n∧X≤n∧n≤Z∧
        (∀ p:ℕ,p.Prime→p∣n→n.factorization p≤1∧p≤2^(z/(Nat.log 2 z+1)+1))∧L∣A*n-1∧R∣A*n+1) ∧
      ∀ p:ℕ,p.Prime→p≠3→p≠5→p.Coprime L∧p.Coprime R := by
  filter_upwards [xing_tagged_log_supply c d,xing_eventual_loss D hD] with z hs hl
  intro Z X q A K hq hq3 hA ha3 ha5 hK hKb hX hXZ hZlo hZhi hw
  obtain ⟨L,R,S,hL,hR,hcount,hS,hprime⟩:=hs Z X q A K hq hq3 hA ha3 ha5 hK hKb hX hXZ hZlo hZhi hw
  let r:=Nat.log 2 z+1
  have hh:= (hl (z/r) (by rfl)).2
  have hle:z/r+(2*r+5)*r≤z/D:=(Nat.le_div_iff_mul_le hD).mpr (by simpa [r,mul_comm] using hh)
  exact ⟨L,R,S,hL,hR,(Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left hle z)).trans hcount,hS,hprime⟩

#print axioms xing_tagged_near_full
end Erdos287
