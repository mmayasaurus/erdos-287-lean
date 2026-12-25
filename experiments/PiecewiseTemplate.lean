import PeriodicTemplateObstruction
import Mathlib.Tactic
open scoped BigOperators
namespace Erdos287
/-- For disjoint bands, lower bounds on necessary template deletions
add. No periodicity or distribution assumption between the bands. -/
theorem sum_band_deletions {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (T : ι → Finset ℕ) (A : Finset ℕ)
    (hdis : ∀ i∈I, ∀ j∈I, i≠j → Disjoint (T i) (T j))
    (k : ι → ℕ)
    (hk : ∀ i∈I, k i≤(T i \ A).card) :
    (∑ i∈I,k i) ≤ ((I.biUnion T) \ A).card := by
  classical
  have he : I.biUnion (fun i=>T i \ A) = (I.biUnion T) \ A := by
    ext x
    simp only [Finset.mem_biUnion,Finset.mem_sdiff]
    constructor
    · rintro ⟨i,hi,hx,ha⟩
      exact ⟨⟨i,hi,hx⟩,ha⟩
    · rintro ⟨⟨i,hi,hx⟩,ha⟩
      exact ⟨i,hi,hx,ha⟩
  rw [←he,Finset.card_biUnion]
  · exact Finset.sum_le_sum hk
  · intro i hi j hj hij
    exact (hdis i hi j hj hij).mono (Finset.sdiff_subset) (Finset.sdiff_subset)

theorem piecewise_periodic_deletions {ι : Type*} [DecidableEq ι]
    (xs : List Nat) (M : Nat) (h : Counterexample xs)
    (hmax : ∀ d∈xs,d≤M)
    (I : Finset ι) (B S1 S2 : ι→Finset ℕ) (q : ι→Nat) (mask : ι→Nat→Bool)
    (hdis : ∀ i∈I, ∀ j∈I, i≠j → Disjoint (B i) (B j))
    (hgap : ∀ i∈I,∀ n, mask i (n%q i)=true ∨ mask i ((n+1)%q i)=true)
    (hB1 : ∀ i∈I,S1 i⊆B i) (hB2 : ∀ i∈I,S2 i⊆B i)
    (h1 : ∀ i∈I,∀ d∈S1 i,d%q i=1%q i)
    (h2 : ∀ i∈I,∀ d∈S2 i,d%q i=2%q i)
    (hf : ∀ i∈I,∀ d∈S1 i∪S2 i,∃ p:Nat,p.Prime∧3<p∧M<3*p∧(d=p∨d=2*p)) :
    (∑ i∈I,min (S1 i).card (S2 i).card) ≤
    ((I.biUnion fun i=>(B i).filter fun d=>mask i (d%q i)=true) \ xs.toFinset).card := by
  classical
  apply sum_band_deletions
  · intro i hi j hj hij
    exact (hdis i hi j hj hij).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  · intro i hi
    exact periodic_gap_mask_deletions xs M (q i) h hmax (mask i) (hgap i hi)
      (B i) (S1 i) (S2 i) (hB1 i hi) (hB2 i hi) (h1 i hi) (h2 i hi) (hf i hi)
#print axioms sum_band_deletions
#print axioms piecewise_periodic_deletions
end Erdos287
