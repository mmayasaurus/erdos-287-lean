import XingVariableSmoothSupply
open Filter
open scoped Topology
namespace Erdos287
set_option maxHeartbeats 500000

/-- The explicit variable loss itself is eventually an arbitrarily small
fraction of z. This preserves the shrinking cutoff while extracting
the near-full count. -/
theorem xing_eventual_variable_loss (D:ℕ) (hD:0<D) :
    ∀ᶠ z:ℕ in atTop,
      let r:=Nat.log 2 z+1
      D*(z/r+(2*r+5)*r)≤z := by
  filter_upwards [xing_eventual_loss D hD] with z hz
  exact (hz (z/(Nat.log 2 z+1)) le_rfl).2

theorem xing_variable_near_full_supply (D c:ℕ) (hD:0<D) :
    ∀ᶠ z:ℕ in atTop,∀ Z X q:ℕ,q.Prime→3≤q→0<X→X≤Z→
      2^z≤Z→Z<2^(z+1)→Z≤2^c*(Z-X)→
      ∃ S:Finset ℕ,2^(z-z/D)≤S.card ∧
        ∀ n∈S,0<n∧Odd n∧¬q∣n∧X≤n∧n≤Z∧
          (∀ p:ℕ,p.Prime→p∣n→n.factorization p≤1∧p≤2^(z/(Nat.log 2 z+1)+1)) := by
  filter_upwards [xing_variable_smooth_supply c,xing_eventual_variable_loss D hD] with z hs hl
  intro Z X q hq hq3 hX hXZ hZlo hZhi hw
  obtain ⟨S,hS,hprop⟩:=hs Z X q hq hq3 hX hXZ hZlo hZhi hw
  have hl':z/(Nat.log 2 z+1)+(2*(Nat.log 2 z+1)+5)*(Nat.log 2 z+1)≤z/D:=
    (Nat.le_div_iff_mul_le hD).mpr (by simpa [mul_comm] using hl)
  exact ⟨S,(Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left hl' z)).trans hS,hprop⟩

#print axioms xing_eventual_variable_loss
#print axioms xing_variable_near_full_supply
end Erdos287
