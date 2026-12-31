import XingCarrierFinset
import XingCarrierGlobal
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 1000000

/-- General exact weighted phase bound; all local missing-power information
is carried by the chosen carrier families and the lower bounds on error. -/
theorem carrier_phase_budget
    (A S:Finset ℕ) (C:ℕ→ℕ→Finset ℕ) (chosen B err:ℕ→ℕ)
    (prev:ℕ→ℕ→ℕ) (Q:ℕ)
    (hC:∀ a∈A,C a (chosen a)⊆S)
    (hB:∀ a∈A,B a≤∑ n∈C a (chosen a),(a^2-(prev a n)^2)*(Q/n)^2)
    (hprev:∀ a∈A,∀ n∈C a (chosen a),prev a n≤a)
    (hsep:∀ a∈A,∀ b∈A,∀ n∈C a (chosen a),n∈C b (chosen b)→a<b→a≤prev b n)
    (herr:∀ a∈A,∀ n∈C a (chosen a),a≤err n):
    (∑ a∈A,B a)≤∑ n∈S,(err n)^2*(Q/n)^2 := by
  classical
  apply carrier_global_budget A S C
    (fun a n=>(a^2-(prev a n)^2)*(Q/n)^2) chosen B
    (fun n=>(err n)^2*(Q/n)^2) hC hB
  intro n hn
  rw [← Finset.sum_filter,← Finset.sum_mul]
  apply Nat.mul_le_mul_right
  apply carrier_segments_bound (A.filter fun a=>n∈C a (chosen a)) (fun a=>prev a n) (err n)
  · intro a ha
    exact hprev a (Finset.mem_filter.mp ha).1 n (Finset.mem_filter.mp ha).2
  · intro a ha b hb hab
    exact hsep a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1 n (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2 hab
  · intro a ha
    exact herr a (Finset.mem_filter.mp ha).1 n (Finset.mem_filter.mp ha).2

/-- An arbitrary prefix-feasible weighted assignment controls all active subsets. -/
theorem carrier_prefix_budget (A:Finset ℕ) (w:ℕ→ℕ) (E T K:ℕ)
    (U:Finset ℕ) (hU:U⊆A)
    (hprefix:∀ a∈A,(∑ b∈A.filter (fun b=>b≤a),w b)≤min T (a^2*K))
    (hE:∀ a∈U,a≤E):
    (∑ a∈U,w a)≤min T (E^2*K) := by
  classical
  by_cases he:U.Nonempty
  · let x:=U.max' he
    have hx:x∈U:=Finset.max'_mem _ _
    have hs:U⊆A.filter (fun b=>b≤x):=by
      intro a ha
      exact Finset.mem_filter.mpr ⟨hU ha,Finset.le_max' _ _ ha⟩
    calc
      _≤∑ a∈A.filter (fun b=>b≤x),w a:=Finset.sum_le_sum_of_subset hs
      _≤min T (x^2*K):=hprefix x (hU hx)
      _≤min T (E^2*K):=min_le_min_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (hE x hx) 2))
  · have hu:U=∅:=Finset.not_nonempty_iff_eq_empty.mp he
    simp [hu]

#print axioms carrier_phase_budget
#print axioms carrier_prefix_budget
end Erdos287
