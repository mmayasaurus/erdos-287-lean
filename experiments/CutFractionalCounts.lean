module
public import CutFractional
@[expose] public section
open scoped BigOperators
namespace Erdos287

/-- Cardinality information from overlapping modular rows can be
charged fractionally together with ordinary gap constraints. This
is stronger than treating each active row as a single obligation. -/
theorem future_fractional_count_mass (B : List Nat)
    (R : Finset Nat) (C : Nat → Nat → Prop) [DecidableRel C]
    (w : Nat → Rat) (k : Nat → Nat) (hB : B.Nodup)
    (hpos : ∀ i∈R,0≤w i)
    (hcover : ∀ i∈R,k i≤(B.toFinset.filter (C i)).card)
    (hcap : ∀ d∈B,(∑ i∈R,if C i d then w i else 0)≤(1:Rat)/d) :
    (∑ i∈R,(k i:Rat)*w i)≤unitSum B := by
  classical
  have hrow : ∀ i∈R,(k i:Rat)*w i≤∑ d∈B.toFinset,if C i d then w i else 0 := by
    intro i hi
    rw [←Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcover i hi) (hpos i hi)
  have hsum := Finset.sum_le_sum hrow
  rw [Finset.sum_comm] at hsum
  have hcol : (∑ d∈B.toFinset,∑ i∈R,if C i d then w i else 0)≤
      ∑ d∈B.toFinset,(1:Rat)/d :=
    Finset.sum_le_sum (fun d hd=>hcap d (List.mem_toFinset.mp hd))
  have he : (∑ d∈B.toFinset,(1:Rat)/d)=unitSum B := List.sum_toFinset _ hB
  exact hsum.trans (hcol.trans_eq he)

#print axioms future_fractional_count_mass
end Erdos287

namespace Erdos287
/-- A heterogeneous family of local linear inequalities can be
combined across overlapping cuts and rows. Each row may use its
own weight on each site, as long as the total price at a selected
site does not exceed its reciprocal. -/
theorem future_general_linear_mass (B : List Nat) (R : Finset Nat)
    (P : Nat→Nat→Rat) (L : Nat→Rat) (hB : B.Nodup)
    (hrow : ∀ i∈R,L i≤∑ d∈B.toFinset,P i d)
    (hcap : ∀ d∈B,(∑ i∈R,P i d)≤(1:Rat)/d) :
    (∑ i∈R,L i)≤unitSum B := by
  classical
  have hsum := Finset.sum_le_sum hrow
  rw [Finset.sum_comm] at hsum
  have hcol : (∑ d∈B.toFinset,∑ i∈R,P i d)≤∑ d∈B.toFinset,(1:Rat)/d :=
    Finset.sum_le_sum (fun d hd=>hcap d (List.mem_toFinset.mp hd))
  exact hsum.trans (hcol.trans_eq (List.sum_toFinset _ hB))

/-- The same price accounting can also cap the mass of omitted
sites: a bound on every selected site yields the complementary
mass identity. -/
theorem future_general_linear_mass_cap (B : List Nat) (R : Finset Nat)
    (P : Nat→Nat→Rat) (U : Nat→Rat) (hB : B.Nodup)
    (hrow : ∀ i∈R,(∑ d∈B.toFinset,P i d)≤U i)
    (hcap : ∀ d∈B,(1:Rat)/d≤∑ i∈R,P i d) :
    unitSum B≤∑ i∈R,U i := by
  classical
  have hsum := Finset.sum_le_sum hrow
  rw [Finset.sum_comm] at hsum
  have hcol : (∑ d∈B.toFinset,(1:Rat)/d)≤∑ d∈B.toFinset,∑ i∈R,P i d :=
    Finset.sum_le_sum (fun d hd=>hcap d (List.mem_toFinset.mp hd))
  exact (List.sum_toFinset (fun d : Nat=>(1:Rat)/d) hB).symm.le.trans (hcol.trans hsum)

#print axioms future_general_linear_mass
#print axioms future_general_linear_mass_cap
end Erdos287
