import ActualPathBlockClassification
open scoped BigOperators
namespace Erdos287
/-- The fixed-relative support bound can achieve any requested
    reciprocal-mass tolerance for denominator intervals of bounded
    multiplicative span, given the classified block certificate. -/
theorem classified_interpolation_small_error {I G:Type*} [DecidableEq I] [AddCommGroup G]
    (A B E:Finset ℕ) (a M Q L:ℕ) (label:ℕ→I) (U:Finset I)
    (w:ℕ→G) (t:G) (z ε:ℚ)
    (hA:gapSafe A a M) (hB:gapSafe B a M)
    (hAI:A⊆Finset.Icc a M) (hBI:B⊆Finset.Icc a M)
    (ha:0<a) (hQ:0<Q) (hL:M≤L*a)
    (hU:∀ n∈(A\B)∪(B\A),label n∈U)
    (hbase:∑ n∈A,w n=t)
    (hz:∀ i∈U,signedDelta A B w (mixedBlockSites A B label {i})=0)
    (hE:Q*E.card≤4*M)
    (hmix:∀ i,(∃ n∈A\B,label n=i)→(∃ n∈B\A,label n=i)→mixedBlockSites A B label {i}⊆E)
    (hclass:∀ i∈U,mixedBlockSites A B label {i}⊆E ∨
      ∃ s:ℕ,(mixedBlockSites A B label {i}).card≤s+1 ∧ Q*s≤M)
    (hlo:∑ n∈A,(1:ℚ)/n≤z) (hhi:z≤∑ n∈B,(1:ℚ)/n)
    (hε:(4*(L:ℚ))/Q+1/(a:ℚ)≤ε) :
    ∃ S⊆Finset.Icc a M,gapSafe S a M ∧ (∑ n∈S,w n)=t ∧
      |(∑ n∈S,(1:ℚ)/n)-z|≤ε := by
  obtain ⟨S,hS,hg,hs,he⟩ := classified_passing_interpolation A B E a M Q label U w t z
    hA hB hAI hBI ha hQ hU hbase hz hE hmix hclass hlo hhi
  refine ⟨S,hS,hg,hs,he.trans (le_trans ?_ hε)⟩
  have ha' : (0:ℚ)<a := by exact_mod_cast ha
  have hQ' : (0:ℚ)<Q := by exact_mod_cast hQ
  have hL' : (M:ℚ)≤(L:ℚ)*a := by exact_mod_cast hL
  push_cast
  apply (div_le_iff₀ (by positivity : (0:ℚ)<(Q:ℚ)*a)).2
  calc
    _ ≤ 4*((L:ℚ)*a)+Q := by linarith
    _ = _ := by field_simp <;> ring
#print axioms classified_interpolation_small_error
end Erdos287
