module
public import AnchorMaxCountBudget
public import AnchorSuffixBudget
public import AnchorOppositeOmissions
public import AnchorDisplacementPeak
@[expose] public section
namespace Erdos287
set_option maxHeartbeats 0
/-- Sufficient exact suffix certificate for ruling out the maximum
harmonic-feasible cardinality, at any scale. -/
theorem max_count_suffix_excluded (a b : Nat) (ys : List Nat)
    (ha : 0<a) (hp : ∀ d ∈ a::ys,0<d) (hg : smallGaps (a::ys))
    (hm : (a::ys).getLast (by simp)=b) (he : unitSum (a::ys)=1)
    (t : Nat) (ht : 0<t) (htn : t ≤ ys.length) (hr : b=a+ys.length+t)
    (hnext : 1<sizeMinMass a b ((a::ys).length+1))
    (J : Finset (Fin (a::ys).length)) (O : Finset Nat)
    (hJ : ∀ i ∈ J, t ≤ i.val)
    (hO : ∀ i ∈ J, ∀ d ∈ O,sizeExtreme false a b (a::ys).length i.val<d ∧ d ≤ b ∧ d∉a::ys)
    (hc : (b-1)*(b-2) ≤ J.card*O.card*(a+2*t-1)) : False := by
  have h1 := max_count_displacement a b ys ha hp hg hm he t ht htn hr hnext
  have h2 := suffix_forbidden_budget a b ys hg hm t htn hr J O hJ hO
  have h3 := Nat.mul_le_mul_right (a+2*t-1) h2
  omega
/-- Sufficient exact prefix certificate for ruling out the maximum
harmonic-feasible cardinality, using disjoint opposite-parity blocks. -/
theorem max_count_prefix_excluded (a b : Nat) (ys : List Nat)
    (ha : 0<a) (hp : ∀ d ∈ a::ys,0<d) (hg : smallGaps (a::ys))
    (hm : (a::ys).getLast (by simp)=b) (he : unitSum (a::ys)=1)
    (t : Nat) (ht : 0<t) (htn : t ≤ ys.length) (hr : b=a+ys.length+t)
    (hnext : 1<sizeMinMass a b ((a::ys).length+1))
    (i : Nat) (hi : i ≤ t) (S : Finset (Nat×Nat))
    (hS : ∀ u ∈ S, a<u.1 ∧ u.1<u.2 ∧ (u.2-u.1)%2=1 ∧
        u.2<(a::ys)[i]'(by simp;omega) ∧ u.1∉a::ys ∧ u.2∉a::ys)
    (hdis : ∀ u ∈ S, ∀ v ∈ S,u≠v → u.2 ≤ v.1 ∨ v.2 ≤ u.1)
    (hc : (b-1)*(b-2) ≤ (t+1-i)*S.card*(a+2*t-1)) : False := by
  have h1 := max_count_displacement a b ys ha hp hg hm he t ht htn hr hnext
  have h2 := opposite_omission_blocks_budget a b ys hg hm t htn hr i hi S hS hdis
  have h3 := Nat.mul_le_mul_right (a+2*t-1) h2
  omega
#print axioms max_count_suffix_excluded
#print axioms max_count_prefix_excluded
end Erdos287
