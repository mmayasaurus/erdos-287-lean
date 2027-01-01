import XingEventualLoss
open Filter
open scoped Topology
namespace Erdos287
set_option maxHeartbeats 500000

/-- Uniform near-full power supply: for each fixed D and relative width,
at every sufficiently large log-scale z, arbitrary endpoints support
at least 2^(z-z/D) odd squarefree q-free integers with all primes at
most 2^(z/D). No analytic supply or scale assumptions remain. -/
theorem xing_eventual_power_supply (D c:ℕ) (hD:0<D) :
    ∀ᶠ z:ℕ in atTop,∀ Z X q:ℕ,q.Prime→3≤q→0<X→X≤Z→
      2^z≤Z→Z<2^(z+1)→Z≤2^c*(Z-X)→
      ∃ S:Finset ℕ,2^(z-z/D)≤S.card ∧
        ∀ n∈S,0<n∧Odd n∧¬q∣n∧X≤n∧n≤Z∧
          (∀ p:ℕ,p.Prime→p∣n→n.factorization p≤1∧p≤2^(z/D)) := by
  obtain ⟨J,hJ⟩:=xing_log_scale_supply
  filter_upwards [xing_eventual_log_separation J c,xing_eventual_loss D hD,eventually_gt_atTop (0:ℕ)] with z hs hl hz
  intro Z X q hq hq3 hX hXZ hZlo hZhi hw
  obtain ⟨j,S,hj,hS,hprop⟩:=hJ z Z c X q hz hq hq3 hX hXZ hZlo hZhi hw hs
  obtain ⟨hprime,hloss⟩:=hl j hj
  have hpr:j+1≤z/D:=(Nat.le_div_iff_mul_le hD).mpr (by simpa [mul_comm] using hprime)
  have hloss':j+(2*(Nat.log 2 z+1)+5)*(Nat.log 2 z+1)≤z/D:=
    (Nat.le_div_iff_mul_le hD).mpr (by simpa [mul_comm] using hloss)
  refine ⟨S,(Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left hloss' z)).trans hS,?_⟩
  intro n hn
  obtain ⟨hn0,hno,hnq,hlo,hhi,hf⟩:=hprop n hn
  exact ⟨hn0,hno,hnq,hlo,hhi,fun p hp hpn=>⟨(hf p hp hpn).1,
    (hf p hp hpn).2.trans (Nat.pow_le_pow_right (by decide) hpr)⟩⟩

#print axioms xing_eventual_power_supply
end Erdos287
