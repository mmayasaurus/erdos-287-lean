import JointCRTReserve
import UpperLayerSweep
open scoped BigOperators
namespace Erdos287

def separatedHoles (F:Finset ℕ) : Prop := ∀ n∈F,n+1∉F

/-- A correction schedule can preserve the gap rule and all
earlier congruences, with a single deletion per step. The local
availability hypothesis may depend on the actual prior holes. -/
theorem joint_single_hole_schedule {ι:Type*} [DecidableEq ι]
    (L:List ι) (I F:Finset ℕ) (a M:ℕ) (D:ι→ℤ) (w:ℕ→ℤ)
    (P:Finset ι)
    (hF:F⊆I) (hsep:separatedHoles F) (ha:a∉F) (hM:M∉F)
    (hpass:∀ i∈P,D i∣∑ n∈I\F,w n)
    (hstep:∀ i∈L,∀ G⊆I,F⊆G→G.card≤F.card+L.length→
      separatedHoles G→a∉G→M∉G→∀ P':Finset ι,
      (∀ j∈P',D j∣∑ n∈I\G,w n)→
      (D i∣∑ n∈I\G,w n) ∨
      ∃ n∈I\G,a<n ∧ n<M ∧ n-1∉G ∧ n+1∉G ∧
        D i∣(∑ n∈I\G,w n)-w n ∧ (∀ j∈P',D j∣w n)) :
    ∃ G⊆I,F⊆G ∧ G.card≤F.card+L.length ∧ separatedHoles G ∧
      a∉G ∧ M∉G ∧ ∀ i∈P∪L.toFinset,D i∣∑ n∈I\G,w n := by
  classical
  -- State an invariant allowing a fixed total budget and arbitrary
  -- starting prefix; the simple list induction consumes that budget.
  have aux:∀ J:List ι,J.toFinset⊆L.toFinset→∀ G⊆I,F⊆G→
      G.card+J.length≤F.card+L.length→separatedHoles G→a∉G→M∉G→
      ∀ P':Finset ι,(∀ i∈P',D i∣∑ n∈I\G,w n)→
      ∃ G'⊆I,G⊆G' ∧ G'.card≤G.card+J.length ∧ separatedHoles G' ∧
        a∉G' ∧ M∉G' ∧ ∀ i∈P'∪J.toFinset,D i∣∑ n∈I\G',w n := by
    intro J
    induction J with
    | nil=>
      intro hJ G hGI hFG hbudget hGsep hGa hGM P' hP'
      exact ⟨G,hGI,by rfl,by simp,hGsep,hGa,hGM,by simpa using hP'⟩
    | cons i J ih=>
      intro hJ G hGI hFG hbudget hGsep hGa hGM P' hP'
      have hi:i∈L:=List.mem_toFinset.mp (hJ (by simp))
      have htail:J.toFinset⊆L.toFinset:=fun x hx=>hJ (by simp [List.mem_toFinset.mp hx])
      rcases hstep i hi G hGI hFG (by omega) hGsep hGa hGM P' hP' with hdone|hnew
      · have hPP:∀ j∈insert i P',D j∣∑ n∈I\G,w n:=by
          intro j hj
          rcases Finset.mem_insert.mp hj with rfl|hj
          · exact hdone
          · exact hP' j hj
        obtain ⟨G',hG'I,hGG',hc,hsep',ha',hM',hpass'⟩:=ih htail G hGI hFG (by simp at hbudget;omega) hGsep hGa hGM _ hPP
        exact ⟨G',hG'I,hGG',by simp;omega,hsep',ha',hM',by simpa [Finset.insert_union,Finset.union_insert] using hpass'⟩
      · obtain ⟨n,hn,hl,hu,hnl,hnu,hnew,hpres⟩:=hnew
        have hni:n∉G:=(Finset.mem_sdiff.mp hn).2
        let K:=insert n G
        have hKI:K⊆I:=Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp hn).1,hGI⟩
        have hGK:G⊆K:=Finset.subset_insert _ _
        have hKc:K.card=G.card+1:=Finset.card_insert_of_notMem hni
        have hKsep:separatedHoles K:=by
          intro v hv hv'
          rcases Finset.mem_insert.mp hv with rfl|hv
          · rcases Finset.mem_insert.mp hv' with hh|hh
            · omega
            · exact hnu hh
          · rcases Finset.mem_insert.mp hv' with hh|hh
            · have he:v=n-1:=by omega
              exact hnl (he ▸ hv)
            · exact hGsep v hv hh
        have hKa:a∉K:=by simp [K,hGa,show a≠n by omega]
        have hKM:M∉K:=by simp [K,hGM,show M≠n by omega]
        have he:I\K=(I\G).erase n:=by ext m;simp [K];tauto
        have hs:=Finset.sum_erase_add (I\G) w hn
        have hsum:∑ m∈I\K,w m=(∑ m∈I\G,w m)-w n:=by rw [he];linarith
        have hPP:∀ j∈insert i P',D j∣∑ m∈I\K,w m:=by
          intro j hj
          rw [hsum]
          rcases Finset.mem_insert.mp hj with rfl|hj
          · exact hnew
          · exact dvd_sub (hP' j hj) (hpres j hj)
        obtain ⟨G',hG'I,hKG',hc,hsep',ha',hM',hpass'⟩:=ih htail K hKI (hFG.trans hGK)
          (by rw [hKc];simp at hbudget;omega) hKsep hKa hKM _ hPP
        exact ⟨G',hG'I,hGK.trans hKG',by simp;omega,hsep',ha',hM',by simpa [Finset.insert_union,Finset.union_insert] using hpass'⟩
  exact aux L (by rfl) F hF (by rfl) (by omega) hsep ha hM P hpass
#print axioms joint_single_hole_schedule
end Erdos287
