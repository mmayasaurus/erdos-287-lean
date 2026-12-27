import AffineMassMonotone
open scoped BigOperators
namespace Erdos287
variable {ι:Type*} [DecidableEq ι]

theorem affine_mass_step_subset (J:Finset ι) (m:ι→Finset ℚ) (r:ι→ℚ) (t:ℚ) (i:ι) :
    ∀ j,affineMassStep J r t m i j⊆m j := by
  intro j
  by_cases he:j=i
  · subst j
    simpa [affineMassStep] using affine_mass_prune_subset J m r t i
  · simp [affineMassStep,he]

theorem affine_mass_sweep_subset (J:Finset ι) (m:ι→Finset ℚ) (r:ι→ℚ) (t:ℚ) (rows:List ι) :
    ∀ j,affineMassSweep J r t m rows j⊆m j := by
  induction rows generalizing m with
  | nil=>intro j;exact Finset.Subset.refl _
  | cons i rows ih=>intro j;exact (ih _ j).trans (affine_mass_step_subset J m r t i j)

def affineMassRounds (J:Finset ι) (r:ι→ℚ) (t:ℚ) (rows:List ι) (m:ι→Finset ℚ) (k:ℕ) : ι→Finset ℚ :=
  Nat.rec m (fun _ n=>affineMassSweep J r t n rows) k

theorem affine_mass_rounds_safe (J:Finset ι) (r x:ι→ℚ) (t:ℚ) (rows:List ι)
    (m:ι→Finset ℚ) (hx:∀ j∈J,x j∈m j) (hs:∑ j∈J,x j=t) (k:ℕ):
    ∀ j∈J,x j∈affineMassRounds J r t rows m k j := by
  induction k with
  | zero=>exact hx
  | succ k ih=>exact affine_mass_sweep_safe J _ r x t ih hs rows

theorem affine_mass_rounds_succ_subset (J:Finset ι) (r:ι→ℚ) (t:ℚ) (rows:List ι)
    (m:ι→Finset ℚ) (k:ℕ):
    ∀ j,affineMassRounds J r t rows m (k+1) j⊆affineMassRounds J r t rows m k j :=
  affine_mass_sweep_subset J _ r t rows

theorem affine_mass_rounds_stable (J:Finset ι) (r:ι→ℚ) (t:ℚ) (rows:List ι)
    (m:ι→Finset ℚ) (k l:ℕ)
    (hk:∀ j∈J,affineMassRounds J r t rows m (k+1) j=affineMassRounds J r t rows m k j):
    ∀ j∈J,affineMassRounds J r t rows m (k+l) j=affineMassRounds J r t rows m k j := by
  induction l with
  | zero=>simp
  | succ l ih=>
    intro j hj
    rw [show k+(l+1)=k+l+1 by omega]
    change affineMassSweep J r t (affineMassRounds J r t rows m (k+l)) rows j=_
    have h₁:=affine_mass_sweep_mono J (affineMassRounds J r t rows m k) (affineMassRounds J r t rows m (k+l)) r t rows
      (fun i hi=>by rw [ih i hi]) j hj
    have h₂:=affine_mass_sweep_mono J (affineMassRounds J r t rows m (k+l)) (affineMassRounds J r t rows m k) r t rows
      (fun i hi=>by rw [ih i hi]) j hj
    change _⊆affineMassRounds J r t rows m (k+1) j at h₁
    change affineMassRounds J r t rows m (k+1) j⊆_ at h₂
    rw [hk j hj] at h₁ h₂
    exact Finset.Subset.antisymm h₁ h₂

/-- A fixed point is reached in at most the initial total menu cardinality
rounds. The bound holds at any scale and for arbitrary finite row menus. -/
theorem affine_mass_rounds_fixed (J:Finset ι) (r:ι→ℚ) (t:ℚ) (rows:List ι)
    (m:ι→Finset ℚ) :
    ∀ j∈J,affineMassRounds J r t rows m ((∑ i∈J,(m i).card)+1) j=
      affineMassRounds J r t rows m (∑ i∈J,(m i).card) j := by
  classical
  let N:=∑ i∈J,(m i).card
  change ∀ j∈J,affineMassRounds J r t rows m (N+1) j=affineMassRounds J r t rows m N j
  by_contra! h
  obtain ⟨j,hj,hjbad⟩:=h
  let T:=fun k=>∑ i∈J,(affineMassRounds J r t rows m k i).card
  have hstrict:∀ k≤N,T (k+1)<T k:=by
    intro k hk
    have hne:∃ i∈J,affineMassRounds J r t rows m (k+1) i≠affineMassRounds J r t rows m k i:=by
      by_contra! h'
      have h1:=affine_mass_rounds_stable J r t rows m k (N-k) h' j hj
      have h2:=affine_mass_rounds_stable J r t rows m k (N+1-k) h' j hj
      rw [show k+(N-k)=N by omega] at h1
      rw [show k+(N+1-k)=N+1 by omega] at h2
      exact hjbad (h2.trans h1.symm)
    obtain ⟨i,hi,hi'⟩:=hne
    unfold T
    exact Finset.sum_lt_sum (fun l _=>Finset.card_le_card (affine_mass_rounds_succ_subset J r t rows m k l))
      ⟨i,hi,Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨affine_mass_rounds_succ_subset J r t rows m k i,hi'⟩)⟩
  have hsum:∀ k≤N+1,T k+k≤N:=by
    intro k
    induction k with
    | zero=>intro _;simp [T,N,affineMassRounds]
    | succ k ih=>
      intro hk
      have h₁:=ih (by omega)
      have h₂:=hstrict k (by omega)
      omega
  have hh:=hsum (N+1) le_rfl
  omega
#print axioms affine_mass_rounds_safe
#print axioms affine_mass_rounds_fixed
end Erdos287
