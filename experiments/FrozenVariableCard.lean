import FrozenProductSupport
import FrozenGreedyDeletion
open scoped BigOperators

/-- A finite family of nonnegative weights can be added one at a
time until its sum lies just below a target. No fixed cardinality. -/
theorem subset_mass_near (S : Finset ℕ) (w : ℕ→ℚ) (T eps : ℚ)
    (he : 0≤eps) (hT : 0≤T)
    (hw : ∀ n∈S,0≤w n ∧ w n≤eps)
    (hm : T≤∑ n∈S,w n) :
    ∃ Q⊆S,0≤T-(∑ n∈Q,w n) ∧ T-(∑ n∈Q,w n)≤eps := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp at hm
    exact ⟨∅,by simp,by simpa using hT,by simp;linarith⟩
  | @insert x S hx ih =>
    have hxw := hw x (Finset.mem_insert_self _ _)
    have hS : ∀ n∈S,0≤w n ∧ w n≤eps := fun n hn=>hw n (Finset.mem_insert_of_mem hn)
    by_cases h : T≤∑ n∈S,w n
    · obtain ⟨Q,hQ,hlo,hhi⟩ := ih hS h
      exact ⟨Q,hQ.trans (Finset.subset_insert _ _),hlo,hhi⟩
    · refine ⟨S,Finset.subset_insert _ _,by linarith,?_⟩
      rw [Finset.sum_insert hx] at hm
      linarith

#print axioms subset_mass_near

/-- Nested gap-valid denominator sets agreeing on a fixed joint
modulus support bracket every intermediate mass to within one term. -/
theorem frozen_variable_card_bracket (S A B : Finset ℕ) (a b D m : ℕ) (T : ℚ)
    (ha : 0<a) (hS : S⊆Finset.Icc a b)
    (hA : A⊆B) (hB : B⊆S) (hg : gapSafe A a b)
    (hf : A∩(S.filter fun n=>¬m∣D/n)=B∩(S.filter fun n=>¬m∣D/n))
    (hlo : (∑ n∈A,(1:ℚ)/n)≤T)
    (hhi : T≤∑ n∈B,(1:ℚ)/n) :
    ∃ C : Finset ℕ,A⊆C ∧ C⊆B ∧ gapSafe C a b ∧
      (∑ n∈C,(D/n:ℕ))%m=(∑ n∈A,(D/n:ℕ))%m ∧
      0≤T-(∑ n∈C,(1:ℚ)/n) ∧ T-(∑ n∈C,(1:ℚ)/n)≤1/(a:ℚ) := by
  classical
  let L := B\A
  have hweight : ∀ n∈L,0≤(1:ℚ)/n ∧ (1:ℚ)/n≤1/(a:ℚ) := by
    intro n hn
    have han := (Finset.mem_Icc.mp (hS (hB (Finset.mem_sdiff.mp hn).1))).1
    exact ⟨by positivity, one_div_le_one_div_of_le (by exact_mod_cast ha) (by exact_mod_cast han)⟩
  have hsplit := Finset.sum_sdiff (f:=fun n : ℕ=>(1:ℚ)/n) hA
  obtain ⟨Q,hQ,hql,hqh⟩ := subset_mass_near L (fun n=>(1:ℚ)/n) (T-∑ n∈A,(1:ℚ)/n) (1/(a:ℚ)) (by positivity) (by linarith) hweight (by dsimp [L];linarith)
  let C := A∪Q
  have hAC : A⊆C := Finset.subset_union_left
  have hCB : C⊆B := Finset.union_subset hA (hQ.trans Finset.sdiff_subset)
  have hCg : gapSafe C a b := ⟨hAC hg.1,hAC hg.2.1,fun i hi hb=> (hg.2.2 i hi hb).imp (fun h=>hAC h) (fun h=>hAC h)⟩
  have hdis : Disjoint A Q := Finset.disjoint_left.mpr (fun n hn hq=>(Finset.mem_sdiff.mp (hQ hq)).2 hn)
  have hmass : (∑ n∈C,(1:ℚ)/n)=(∑ n∈A,(1:ℚ)/n)+∑ n∈Q,(1:ℚ)/n := Finset.sum_union hdis
  have hcf : C∩(S.filter fun n=>¬m∣D/n)=A∩(S.filter fun n=>¬m∣D/n) := by
    apply Finset.Subset.antisymm
    · rw [hf]
      exact Finset.inter_subset_inter_right hCB
    · exact Finset.inter_subset_inter_right hAC
  refine ⟨C,hAC,hCB,hCg,frozen_product_preserves S C A D m (hCB.trans hB) (hA.trans hB) hcf,?_,?_⟩
  · rw [hmass];linarith
  · rw [hmass];linarith
#print axioms frozen_variable_card_bracket
