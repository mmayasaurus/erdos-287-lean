import QuantitativePhaseBlocks
import AnchorMaximalEventually
import ThreeCofactorForbidden
open scoped BigOperators
/-- A fixed grid of length 4H blocks in the upper tail.  If a block
fails to contain a prime or twice a prime, H distinct starts belong
to the same exceptional set. No analytic estimate is assumed here. -/
theorem prime_phase_grid_wider (xs : List ℕ) (M A K H : ℕ)
    (hx : Erdos287.Counterexample xs) (hmax : ∀ d∈xs,d≤M)
    (hM : 48≤M) (hH : 0<H) (hA : M < 2*A)
    (hB : A+4*H*K≤M)
    (ha : ∃ a∈xs,a < A) (hb : ∃ b∈xs,A+4*H*K≤b)
    (E : Finset ℕ)
    (hE : ∀ u, (A/2≤u ∧ u≤M) → (∀ p,u≤p → p≤u+H → ¬p.Prime) → u∈E) :
    K*H≤(oneGaps xs.toFinset 0 M).card*H+2*E.card := by
  classical
  let f : ℕ→ℕ := fun i=>A+4*H*i
  let g : ℕ→ℕ := fun i=>(f i+1)/2
  let P : ℕ→Prop := fun i=>∃ p,p.Prime ∧ f i≤p ∧ p < f i+4*H
  let Q : ℕ→Prop := fun i=>∃ q,q.Prime ∧ f i≤2*q ∧ 2*q < f i+4*H
  have hfB : ∀ i < K,f i+4*H≤A+4*H*K := by
    intro i hi
    dsimp [f]
    have h := Nat.mul_le_mul_left (4*H) (show i+1≤K by omega)
    rw [Nat.mul_add] at h
    omega
  have hsep : ∀ i < K,∀ j < K,i < j → f i+4*H≤f j := by
    intro i hi j hj hij
    dsimp [f]
    have h := Nat.mul_le_mul_left (4*H) (show i+1≤j by omega)
    rw [Nat.mul_add] at h
    omega
  let p : ℕ→ℕ := fun i=>if h:P i then Classical.choose h else 0
  let q : ℕ→ℕ := fun i=>if h:Q i then Classical.choose h else 0
  let l : ℕ→ℕ := fun i=>min (p i) (2*q i)
  let r : ℕ→ℕ := fun i=>max (p i) (2*q i)
  -- Use a fixed pair of ordered block endpoints when a block is bad.
  let L : ℕ→ℕ := fun i=>if P i ∧ Q i then l i else f i
  let R : ℕ→ℕ := fun i=>if P i ∧ Q i then r i else f i
  have hpq : ∀ i, P i → Q i →
      (p i).Prime ∧ f i≤p i ∧ p i < f i+4*H ∧ (q i).Prime ∧ f i≤2*q i ∧ 2*q i < f i+4*H := by
    intro i hp hq
    have hp' := Classical.choose_spec hp
    have hq' := Classical.choose_spec hq
    simp only [p,q,dif_pos hp,dif_pos hq]
    exact ⟨hp'.1,hp'.2.1,hp'.2.2,hq'.1,hq'.2.1,hq'.2.2⟩
  have hLR : ∀ i, f i≤L i ∧ R i≤f i+4*H := by
    intro i
    by_cases h:P i∧Q i
    · obtain ⟨_,hp,hp',_,hq,hq'⟩ := hpq i h.1 h.2
      simp [L,R,h,l,r,le_min_iff,max_le_iff,hp,hq,hp'.le,hq'.le]
    · simp [L,R,h]
  have hgap : ∀ i,  A ≤ i → i < A+4*H*K-1 → i ∈ xs.toFinset ∨ i+1 ∈ xs.toFinset := by
    intro i hi hj
    obtain ⟨a,ha,ha'⟩ := ha
    obtain ⟨b,hb,hb'⟩ := hb
    simpa using Erdos287.gap_two_internal_hit xs i hx.2.2.1 ⟨a,ha,by omega⟩ ⟨b,hb,by omega⟩
  have h := quantitative_phase_blocks xs.toFinset (Finset.range K) E A (A+4*H*K-1) H hgap P Q f g ?_ ?_ ?_ ?_ L R ?_ ?_
  · rw [Finset.card_range] at h
    have hsub : oneGaps xs.toFinset A (A+4*H*K-1)⊆oneGaps xs.toFinset 0 M := by
      intro i hi
      obtain ⟨hi,hs⟩ := Finset.mem_filter.mp hi
      obtain ⟨hil,hih⟩ := Finset.mem_Icc.mp hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,hs⟩
    have hh := Nat.mul_le_mul_right H (Finset.card_le_card hsub)
    omega
  · intro i hi hp j hj
    have hi' := Finset.mem_range.mp hi
    have hb' := hfB i hi'
    have hfA : A≤f i := by simp [f]
    apply hE _ (by omega)
    intro v hv hv'
    intro hpr
    exact hp ⟨v,hpr,by omega,by omega⟩
  · intro i hi hq j hj
    have hi' := Finset.mem_range.mp hi
    have hb' := hfB i hi'
    have hfA : A≤f i := by simp [f]
    have hg' : f i≤2*g i ∧ 2*g i≤f i+1 := by dsimp [g]; omega
    apply hE _ (by omega)
    intro v hv hv' hpr
    exact hq ⟨v,hpr,by omega,by omega⟩
  · intro i hi j hj hn
    rcases lt_or_gt_of_ne hn with h|h
    · left; have := hsep i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj) h; omega
    · right; have := hsep j (Finset.mem_range.mp hj) i (Finset.mem_range.mp hi) h; omega
  · intro i hi j hj hn
    rcases lt_or_gt_of_ne hn with h|h
    · left; have := hsep i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj) h; dsimp [g]; omega
    · right; have := hsep j (Finset.mem_range.mp hj) i (Finset.mem_range.mp hi) h; dsimp [g]; omega
  · intro i hi hp hq
    obtain ⟨hp',hp1,hp2,hq',hq1,hq2⟩ := hpq i hp hq
    have hi' := Finset.mem_range.mp hi
    have hb' := hfB i hi'
    have hfA : A≤f i := by simp [f]
    have hpo : p i%2=1 := by
      have hodd := hp'.odd_of_ne_two (by omega)
      exact Nat.odd_iff.mp hodd
    have hn1 := (Erdos287.prime_or_double_forbidden xs M (p i) hx hmax hp' (by omega) (by omega)).1
    have hn2 := (Erdos287.three_cofactor_forbidden xs M (q i) hx hmax hq' (by omega) (by omega)).2.1
    simp only [L,R,if_pos (show P i∧Q i from ⟨hp,hq⟩),l,r]
    rcases le_total (p i) (2*q i) with he|he
    · rw [min_eq_left he,max_eq_right he]
      exact ⟨by omega,by omega,by omega,by simpa using hn1,by simpa using hn2,by omega⟩
    · rw [min_eq_right he,max_eq_left he]
      exact ⟨by omega,by omega,by omega,by simpa using hn2,by simpa using hn1,by omega⟩
  · intro i hi j hj hn
    rcases lt_or_gt_of_ne hn with h|h
    · left; have := hsep i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj) h
      exact (hLR i).2.trans (this.trans (hLR j).1)
    · right; have := hsep j (Finset.mem_range.mp hj) i (Finset.mem_range.mp hi) h
      exact (hLR j).2.trans (this.trans (hLR i).1)
#print axioms prime_phase_grid_wider
