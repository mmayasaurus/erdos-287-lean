import PengEdgePeriodHeight
import DivisorPowerBudget
open scoped BigOperators
namespace Erdos287
/-- Under one compatible translation, every edge going forward
from a label contributes a distinct divisor of the translated
label. A simple divisor bound controls the total edge count. -/
theorem peng_translated_degree_bound (a u k:ℕ) (J:Finset ℕ)
    (hu:0<u) (hk:0<k)
    (hJ:∀ b∈J,a<b∧(b-a)∣u+a):
    J.card^k≤(k+1)^(k*2^k)*(u+a) := by
  have hi:Set.InjOn (fun b:ℕ=>b-a) J:=by
    intro b hb c hc he
    have h1: a<b:=(hJ b hb).1
    have h2: a<c:=(hJ c hc).1
    change b-a=c-a at he
    omega
  have hs:J.image (fun b=>b-a)⊆(u+a).divisors:=by
    intro d hd
    obtain ⟨b,hb,rfl⟩:=Finset.mem_image.mp hd
    exact Nat.mem_divisors.mpr ⟨(hJ b hb).2,by positivity⟩
  have hc:=Finset.card_le_card hs
  rw [Finset.card_image_of_injOn hi] at hc
  exact (Nat.pow_le_pow_left hc k).trans (divisor_power_budget (u+a) k (by positivity) hk)
#print axioms peng_translated_degree_bound
end Erdos287
