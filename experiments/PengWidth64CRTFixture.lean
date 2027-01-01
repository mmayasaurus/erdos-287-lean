import PengWidthSevenFixture
import PengFiniteEdgeGeneric
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000
/-- Anchored width-64 candidate: the endpoints 0 and 64 imply
that the common translation is divisible by 64. Each of the
six lower valuation classes must be represented. We test
pairwise compatibility only, which ignores no CRT constraints. -/
def width64PairOK (A:Finset ℕ):Prop :=
  ∀ i∈(A×ˢA).filter (fun e=>e.1<e.2),
    ∀ j∈(A×ˢA).filter (fun e=>e.1<e.2),
    i.1≡j.1 [MOD Nat.gcd (i.2-i.1) (j.2-j.1)]

theorem width64_first_four_candidates (a b c d:ℕ)
    (ha:a∈({16,48}:Finset ℕ)) (hb:b∈({8,24,40,56}:Finset ℕ))
    (hc:c∈({4,12,20,28,36,44,52,60}:Finset ℕ))
    (hd:d∈({2,6,10,14,18,22,26,30,34,38,42,46,50,54,58,62}:Finset ℕ))
    (h:width64PairOK {0,64,32,a,b,c,d}):
    (a=16∧b=40∧c=28∧d=10)∨(a=48∧b=24∧c=36∧d=54) := by
  have htest : ∀ a∈({16,48}:Finset ℕ),∀ b∈({8,24,40,56}:Finset ℕ),
    ∀ c∈({4,12,20,28,36,44,52,60}:Finset ℕ),
    ∀ d∈({2,6,10,14,18,22,26,30,34,38,42,46,50,54,58,62}:Finset ℕ),
    width64PairOK {0,64,32,a,b,c,d} →
    (a=16∧b=40∧c=28∧d=10)∨(a=48∧b=24∧c=36∧d=54) := by
    unfold width64PairOK
    decide +kernel
  exact htest a ha b hb c hc d hd h

theorem width64_last_color_fails (e:ℕ) (he:e∈(Finset.Icc 1 63).filter (fun n=>n%2=1)):
    ¬width64PairOK {0,64,32,16,40,28,10,e}∧
    ¬width64PairOK {0,64,32,48,24,36,54,e} := by
  have htest : ∀ e∈(Finset.Icc 1 63).filter (fun n=>n%2=1),
    ¬width64PairOK {0,64,32,16,40,28,10,e}∧
    ¬width64PairOK {0,64,32,48,24,36,54,e} := by
    unfold width64PairOK
    decide +kernel
  exact htest e he
#print axioms width64_first_four_candidates
#print axioms width64_last_color_fails
end Erdos287
