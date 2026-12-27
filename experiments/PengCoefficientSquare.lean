import PengCoefficientBarrier
open scoped BigOperators
namespace Erdos287
/-- The neighbor degree forces a quadratic coefficient lower bound
(up to the unavoidable ceiling of the square root). -/
theorem peng_neighbor_quadratic (a:ℕ) (J:Finset ℕ) (ha:0<a)
    (h:∀ b∈J,a<b∧(b-a)∣a):
    (J.card-2)^2≤4*a := by
  let s:=a.sqrt+1
  have hs:a≤s*s:=by
    dsimp [s]
    have h':a<(a.sqrt+1)*(a.sqrt+1):=Nat.lt_succ_sqrt a
    omega
  have hh:=peng_neighbor_coefficient_budget a s J ha hs h
  have he:J.card-2≤2*a.sqrt:=by dsimp [s] at hh;omega
  have hsq: (a.sqrt)^2≤a:=by
    simpa [pow_two] using Nat.sqrt_le' a
  calc
    _≤(2*a.sqrt)^2:=Nat.pow_le_pow_left he _
    _≤4*a:=by nlinarith

theorem peng_all_pair_degree (A:Finset ℕ) (a:ℕ) (ha:a∈A) (hp:0<a)
    (hmin:∀ b∈A,a≤b)
    (hdiv:∀ b∈A,b≠a→(b-a)∣a):
    (A.card-3)^2≤4*a := by
  have hh:=peng_neighbor_quadratic a (A.erase a) hp (fun b hb=>by
    obtain ⟨hne,hm⟩:=Finset.mem_erase.mp hb
    exact ⟨lt_of_le_of_ne (hmin b hm) (Ne.symm hne),hdiv b hm hne⟩)
  rw [Finset.card_erase_of_mem ha] at hh
  simpa [Nat.sub_sub] using hh

/-- The same arithmetic does not require a complete graph: for
any vertex whose neighbors lie above it, the outgoing degree
has this lower bound on its coefficient. -/
theorem peng_degree_to_lcm (a D:ℕ) (J:Finset ℕ) (ha:0<a)
    (hD:0<D) (hda:a∣D) (h:∀ b∈J,a<b∧(b-a)∣a):
    (J.card-2)^2≤4*D := by
  exact (peng_neighbor_quadratic a J ha h).trans (Nat.mul_le_mul_left 4 (Nat.le_of_dvd hD hda))
#print axioms peng_neighbor_quadratic
#print axioms peng_all_pair_degree
#print axioms peng_degree_to_lcm
end Erdos287
