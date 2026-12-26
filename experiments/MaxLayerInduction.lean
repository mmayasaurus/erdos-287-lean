import JointSortedLayerCount
open scoped BigOperators
namespace Erdos287

/-- A maximal-layer algorithm can decrement an exponent vector
one coordinate at a time. The measure is the sum of remaining
digits, and all unprocessed physical powers decrease. -/
theorem maximal_layer_induction (P:Finset ℕ) (k:ℕ→ℕ)
    (PropState:(ℕ→ℕ)→Prop)
    (hstart:PropState k)
    (hstep:∀ j:ℕ→ℕ,PropState j→∀ p∈P,0<j p→
      (∀ q∈P,0<j q→q^j q≤p^j p)→
      PropState (Function.update j p (j p-1))) :
    ∃ j:ℕ→ℕ,PropState j ∧ ∀ p∈P,j p=0 := by
  classical
  let μ:=fun j:ℕ→ℕ=>∑ p∈P,j p
  have aux:∀ N:ℕ,∀ j:ℕ→ℕ,μ j=N→PropState j→
      ∃ t:ℕ→ℕ,PropState t ∧ ∀ p∈P,t p=0 := by
    intro N
    induction N using Nat.strong_induction_on with
    | ind N ih=>
      intro j hj hstate
      by_cases hz:∀ p∈P,j p=0
      · exact ⟨j,hstate,hz⟩
      · push_neg at hz
        obtain ⟨p,hp,hpos⟩:=hz
        let R:=P.filter (fun q=>0<j q)
        have hR:R.Nonempty:=⟨p,Finset.mem_filter.mpr ⟨hp,by omega⟩⟩
        obtain ⟨q,hq,hmax⟩:=Finset.exists_mem_eq_sup _ hR (fun q=>q^j q)
        obtain ⟨hqP,hqj⟩:=Finset.mem_filter.mp hq
        have hmax':∀ s∈P,0<j s→s^j s≤q^j q:=by
          intro s hs hsj
          rw [←hmax]
          exact Finset.le_sup (s:=R) (f:=fun q=>q^j q) (Finset.mem_filter.mpr ⟨hs,hsj⟩)
        let j':=Function.update j q (j q-1)
        have hstate':PropState j':=hstep j hstate q hqP hqj hmax'
        have hμ:μ j'<N:=by
          have h1:=Finset.sum_erase_add P j hqP
          have h2:=Finset.sum_erase_add P j' hqP
          have he:(∑ s∈P.erase q,j' s)=∑ s∈P.erase q,j s:=by
            apply Finset.sum_congr rfl
            intro s hs
            exact Function.update_of_ne (Finset.mem_erase.mp hs).1 _ _
          rw [he] at h2
          have hq':j' q=j q-1:=Function.update_self _ _ _
          change ∑ s∈P,j' s<N
          change ∑ s∈P,j s=N at hj
          omega
        exact ih (μ j') hμ j' rfl hstate'
  exact aux (μ k) k rfl hstart
#print axioms maximal_layer_induction
end Erdos287
