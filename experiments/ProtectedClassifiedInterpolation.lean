import ActualPathBlockClassification
import ReserveProtectedInterpolation
open Filter
open scoped BigOperators
namespace Erdos287
theorem protected_classified_interpolation {I G:Type*} [DecidableEq I] [AddCommGroup G]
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
    ∃ S⊆Finset.Icc a M,A∩B⊆S ∧ gapSafe S a M ∧ (∑ n∈S,w n)=t ∧
      |(∑ n∈S,(1:ℚ)/n)-z|≤((4*M+Q:ℕ):ℚ)/(Q*a) :=
  protected_passing_path A B E a M Q (4*M+Q) label U w t z
    hA hB hAI hBI ha hQ hU hbase hz (hE.trans (by omega)) hmix
    (block_class_budget A B E label U M Q hE hclass) hlo hhi
#print axioms protected_classified_interpolation
end Erdos287
