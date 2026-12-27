import AnchorMarginalCosts
open scoped BigOperators
namespace Erdos287

/-- The chosen marginal terms form exactly the disjoint union of
the segment-prefix sets, represented as pairs (segment,index). -/
def chosenMarginals {I : Type*} [DecidableEq I] (J : Finset I) (r : I→ℕ) :
    Finset (I×ℕ) :=
  J.biUnion (fun i => (Finset.range (r i)).image (fun j=>(i,j)))

theorem chosen_marginals_mem {I : Type*} [DecidableEq I]
    (J : Finset I) (r : I→ℕ) (i:I) (j:ℕ) :
    (i,j)∈chosenMarginals J r ↔ i∈J ∧ j<r i := by
  classical
  simp [chosenMarginals]

theorem chosen_marginals_sum {I : Type*} [DecidableEq I]
    (J : Finset I) (r : I→ℕ) (c : I×ℕ→ℚ) :
    (∑ x∈chosenMarginals J r,c x)=∑ i∈J,∑ j∈Finset.range (r i),c (i,j) := by
  classical
  unfold chosenMarginals
  rw [Finset.sum_biUnion]
  · apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_image]
    intro j _ k _ he
    exact congrArg Prod.snd he
  · intro i hi j hj hij
    change Disjoint ((Finset.range (r i)).image (fun k=>(i,k))) ((Finset.range (r j)).image (fun k=>(j,k)))
    rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨n,hn,he⟩ := Finset.mem_image.mp hy
    exact hij (congrArg Prod.fst he).symm

theorem chosen_marginals_card {I : Type*} [DecidableEq I]
    (J : Finset I) (r : I→ℕ) :
    (chosenMarginals J r).card=∑ i∈J,r i := by
  have hh := chosen_marginals_sum J r (fun _=>1)
  simp at hh
  exact_mod_cast hh

/-- Budget proof for actual segments, at any scale. A proposed
mandatory set of surplus terms can be excluded by a cheaper-set
certificate for the remaining total count. -/
theorem anchor_marginal_quota {I : Type*} [DecidableEq I]
    (J : Finset I) (a b n r : I→ℕ)
    (hn : ∀ i∈J,0<n i)
    (hlo : ∀ i∈J,a i+n i-1≤b i)
    (hhi : ∀ i∈J,b i≤a i+2*(n i-1))
    (hr : ∀ i∈J,r i≤b i-a i-(n i-1))
    (T : ℚ) (hbudget : (∑ i∈J,sizeMinMass (a i) (b i) (n i+r i))≤T)
    (mandatory low : Finset (I×ℕ))
    (hsub : mandatory⊆chosenMarginals J r)
    (hcard : low.card=(chosenMarginals J r\mandatory).card)
    (hle : ∀ x∈low,∀ y∈(chosenMarginals J r\mandatory)\low,
      anchorMarginal (a x.1) (b x.1) (n x.1) x.2≤
      anchorMarginal (a y.1) (b y.1) (n y.1) y.2)
    (hstrict : T <
      (∑ i∈J,sizeMinMass (a i) (b i) (n i))+
      (∑ x∈mandatory,anchorMarginal (a x.1) (b x.1) (n x.1) x.2)+
      ∑ x∈low,anchorMarginal (a x.1) (b x.1) (n x.1) x.2) : False := by
  let c : I×ℕ→ℚ := fun x=>anchorMarginal (a x.1) (b x.1) (n x.1) x.2
  have h := anchor_marginal_global J a b n r hn hlo hhi hr
  have hs := chosen_marginals_sum J r c
  rw [h,←hs] at hbudget
  exact quota_budget_exclusion c (chosenMarginals J r) mandatory low
    (T-∑ i∈J,sizeMinMass (a i) (b i) (n i)) hsub hcard hle
    (by linarith) (by dsimp [c]; linarith)

#print axioms chosen_marginals_card
#print axioms anchor_marginal_quota
end Erdos287
