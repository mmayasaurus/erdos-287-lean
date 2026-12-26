import BoundedMultipleContact
open scoped BigOperators
namespace Erdos287

/-- The prime 41 is below half the upper endpoint, so the
upper-half-prime test cannot directly use it. Its multiple 82
and the prime 83 still form an adjacent forced-omission pair. -/
theorem bounded_multiple_41_83_fixture (A:Finset ℕ)
    (hA:A⊆Finset.Icc 40 100) (hg:gapSafe A 40 100)
    (h41:(∑ n∈A,Nat.lcmUpto 100/n)%41=0)
    (h83:(∑ n∈A,Nat.lcmUpto 100/n)%83=0) : False := by
  apply bounded_multiple_exception_contact A {83} {41} 40 100 83 83 1 0 (fun _=>83) 2 2 2
    (by decide) (by decide) hA hg
  · decide +kernel
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · intro p hp
    simp at hp
    rcases hp with rfl|rfl
    · exact h41
    · exact h83
  · decide +kernel
#print axioms bounded_multiple_41_83_fixture
end Erdos287
