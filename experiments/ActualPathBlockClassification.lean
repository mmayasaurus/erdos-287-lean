import BoundedPassingMaskPath
import PrimitivePureRowBudget
open scoped BigOperators
namespace Erdos287

/-- If mixed support is small and each pure block has at most one
    zero-free remainder plus one site, the common bound 4M+Q
    controls every block. This does not assume all pure blocks
    together are sparse. -/
theorem block_class_budget {I:Type*} [DecidableEq I]
    (A B E:Finset ℕ) (label:ℕ→I) (U:Finset I) (M Q:ℕ)
    (hE:Q*E.card≤4*M)
    (hclass:∀ i∈U,mixedBlockSites A B label {i}⊆E ∨
      ∃ s:ℕ,(mixedBlockSites A B label {i}).card≤s+1 ∧ Q*s≤M) :
    ∀ i∈U,Q*(mixedBlockSites A B label {i}).card≤4*M+Q := by
  intro i hi
  rcases hclass i hi with h|⟨s,hs,hQ⟩
  · exact ((Nat.mul_le_mul_left Q (Finset.card_le_card h)).trans hE).trans (by omega)
  · have hh := Nat.mul_le_mul_left Q hs
    rw [Nat.mul_add,Nat.mul_one] at hh
    omega

/-- Use the classified block budget to approximate a passing target
    without imposing a global bound on all pure blocks. -/
theorem classified_passing_interpolation {I G:Type*} [DecidableEq I] [AddCommGroup G]
    (A B E:Finset ℕ) (a M Q:ℕ) (label:ℕ→I) (U:Finset I)
    (w:ℕ→G) (t:G) (z:ℚ)
    (hA:gapSafe A a M) (hB:gapSafe B a M)
    (hAI:A⊆Finset.Icc a M) (hBI:B⊆Finset.Icc a M)
    (ha:0<a) (hQ:0<Q)
    (hU:∀ n∈(A\B)∪(B\A),label n∈U)
    (hbase:∑ n∈A,w n=t)
    (hz:∀ i∈U,signedDelta A B w (mixedBlockSites A B label {i})=0)
    (hE:Q*E.card≤4*M)
    (hmix:∀ i,(∃ n∈A\B,label n=i)→(∃ n∈B\A,label n=i)→mixedBlockSites A B label {i}⊆E)
    (hclass:∀ i∈U,mixedBlockSites A B label {i}⊆E ∨
      ∃ s:ℕ,(mixedBlockSites A B label {i}).card≤s+1 ∧ Q*s≤M)
    (hlo:∑ n∈A,(1:ℚ)/n≤z) (hhi:z≤∑ n∈B,(1:ℚ)/n) :
    ∃ S⊆Finset.Icc a M,gapSafe S a M ∧ (∑ n∈S,w n)=t ∧
      |(∑ n∈S,(1:ℚ)/n)-z|≤((4*M+Q:ℕ):ℚ)/(Q*a) :=
  bounded_passing_mask_path A B E a M Q (4*M+Q) label U w t z
    hA hB hAI hBI ha hQ hU hbase hz (hE.trans (by omega)) hmix
    (block_class_budget A B E label U M Q hE hclass) hlo hhi
#print axioms block_class_budget
#print axioms classified_passing_interpolation
end Erdos287
