import HighCoreActualRowIff
open scoped BigOperators
namespace Erdos287

/-- If uppermost layers are separated, all their sites may be
omitted. Other protected core sites remain selected; their
weights vanish at the top precision. The lower layers repair
the rest by the exact reduction. -/
theorem separated_top_core_feasible (P C:Finset ℕ) (h t:ℕ→ℕ) (a M K:ℕ)
    (ha:0<a) (hM:K*K<M)
    (hP:∀ p∈P,p.Prime ∧ 1≤h p ∧ h p≤t p ∧ t p≤Nat.log p M+1 ∧ M≤K*p^h p)
    (hC:C⊆highCarrierSupport (Finset.Icc a M) P (fun p=>p^h p))
    (hendpoint:∀ n∈highCarrierSupport (Finset.Icc a M) P (fun p=>p^h p),n=a ∨ n=M→n∈C)
    (hcontact:∀ n∈highCarrierSupport (Finset.Icc a M) P (fun p=>p^h p),
      n+1∈highCarrierSupport (Finset.Icc a M) P (fun p=>p^h p)→n∈C ∧ n+1∈C)
    (hwide:∀ p∈P,∀ j,h p≤j→j<t p→a+p^j*(2*(p+(C∩highRow (Finset.Icc a M) (fun p=>p^h p) p).card)+1)<M) :
    let I:=Finset.Icc a M
    let H:=highCarrierSupport I P (fun p=>p^h p)
    let T:=highCarrierSupport I P (fun p=>p^t p)
    a∉T→M∉T→separatedHoles T→
      ∃ S⊆H,a∉H\S ∧ M∉H\S ∧ separatedHoles (H\S) ∧
        ∀ p∈P,p^(Nat.log p M+1-h p)∣∑ n∈S,Nat.lcmUpto M/n := by
  classical
  dsimp only
  intro haT hMT hsep
  let I:=Finset.Icc a M
  let H:=highCarrierSupport I P (fun p=>p^h p)
  let T:=highCarrierSupport I P (fun p=>p^t p)
  apply (high_core_actual_row_iff P C h t a M K ha hM hP hC hendpoint hcontact hwide).mpr
  let U:=C\T
  refine ⟨U,Finset.sdiff_subset,?_,?_,?_,?_⟩
  · intro hn
    exact Finset.mem_sdiff.mpr ⟨hendpoint a hn (Or.inl rfl),haT⟩
  · intro hn
    exact Finset.mem_sdiff.mpr ⟨hendpoint M hn (Or.inr rfl),hMT⟩
  · intro n hn hn'
    by_cases ht:n∈T
    · exact Or.inr (Finset.mem_sdiff.mpr ⟨hn',hsep n ht⟩)
    · exact Or.inl (Finset.mem_sdiff.mpr ⟨hn,ht⟩)
  · intro p hp
    refine ⟨∅,Finset.empty_subset _,?_⟩
    rw [Finset.union_empty]
    apply Finset.dvd_sum
    intro n hn
    obtain ⟨hnU,hnR⟩:=Finset.mem_inter.mp hn
    have hnI: n∈I:=(Finset.mem_filter.mp hnR).1
    have hnpos:0<n ∧ n≤M:=⟨ha.trans_le (Finset.mem_Icc.mp hnI).1,(Finset.mem_Icc.mp hnI).2⟩
    have hnd:¬p^t p∣n:=fun hd=>(Finset.mem_sdiff.mp hnU).2 (Finset.mem_biUnion.mpr ⟨p,hp,Finset.mem_filter.mpr ⟨hnI,hd⟩⟩)
    by_cases he:t p=Nat.log p M+1
    · simp [he]
    · have h1:=hP p hp
      rw [show Nat.log p M+1-t p=Nat.log p M-t p+1 by omega]
      exact off_high_row_weight_dvd M p (t p) n h1.1 (by omega) (by omega) hnpos hnd
#print axioms separated_top_core_feasible
end Erdos287
