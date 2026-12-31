import XingCarrierCharge
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 1000000

/-- Per-site charge assignment, equivalent to a telescoping increment sum. -/
def carrierCharges (prev:ℕ) (xs:List ℕ):List (ℕ×ℕ) :=
  match xs with
  | [] => []
  | x::ys => (x,x^2-prev^2)::carrierCharges x ys

theorem carrier_charge_list (prev:ℕ) (xs:List ℕ) (active:ℕ→Bool):
    carrierCharge prev xs active=((carrierCharges prev xs).map
      (fun z=>if active z.1 then z.2 else 0)).sum := by
  induction xs generalizing prev with
  | nil => rfl
  | cons x xs ih => simp [carrierCharge,carrierCharges,ih]

/-- Abstract weighted double counting. Each row must choose one of its
available carrier families; each column has a proved local charge ceiling.
Only retained sites belong to S. -/
theorem carrier_global_budget {α β γ:Type*} [DecidableEq α] [DecidableEq β]
    (A:Finset α) (S:Finset β) (C:α→γ→Finset β) (cost:α→β→ℕ)
    (chosen:α→γ) (B:α→ℕ) (energy:β→ℕ)
    (hC:∀ a∈A,C a (chosen a)⊆S)
    (hB:∀ a∈A,B a≤∑ n∈C a (chosen a),cost a n)
    (hcol:∀ n∈S,(∑ a∈A,if n∈C a (chosen a) then cost a n else 0)≤energy n):
    (∑ a∈A,B a)≤∑ n∈S,energy n := by
  classical
  calc
    _≤∑ a∈A,∑ n∈C a (chosen a),cost a n:=Finset.sum_le_sum hB
    _=∑ a∈A,∑ n∈S,if n∈C a (chosen a) then cost a n else 0:=by
      apply Finset.sum_congr rfl
      intro a ha
      rw [←Finset.sum_filter]
      congr 1
      ext n
      simp only [Finset.mem_filter]
      exact ⟨fun hn=>⟨hC a ha hn,hn⟩,fun hn=>hn.2⟩
    _=∑ n∈S,∑ a∈A,if n∈C a (chosen a) then cost a n else 0:=Finset.sum_comm
    _≤_:=Finset.sum_le_sum hcol

#print axioms carrier_charge_list
#print axioms carrier_global_budget
end Erdos287
