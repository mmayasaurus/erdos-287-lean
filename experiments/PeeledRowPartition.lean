import SignedBlockPeelingPartition
import DisjointRowPartition
open scoped BigOperators
namespace Erdos287

/-- A neutral signed row decomposes into pure primitive blocks and
one residual block. The latter is the only possible mixed block. -/
theorem peeled_row_partition {G:Type*} [AddCommGroup G]
    (P N J K:Finset ℕ) (w:ℕ→G)
    (hd:Disjoint P N) (hJ:J⊆P) (hK:K⊆N)
    (hP:∑ n∈P\J,w n=0) (hN:∑ n∈N\K,w n=0)
    (hR:(∑ n∈J,w n)=(∑ n∈K,w n)) :
    ∃ F:Finset (Finset ℕ),F.biUnion id=P∪N ∧
      (↑F:Set (Finset ℕ)).PairwiseDisjoint id ∧
      ∀ H∈F,(H⊆J∪K ∧ (∑ n∈H∩P,w n)=(∑ n∈H∩N,w n)) ∨
        (H⊆P\J ∧ primitiveZero w H) ∨ (H⊆N\K ∧ primitiveZero w H) := by
  classical
  obtain ⟨U,hU,hUd,hUp⟩ := zero_partition w (P\J) hP
  obtain ⟨V,hV,hVd,hVp⟩ := zero_partition w (N\K) hN
  let C : Fin 3→Finset ℕ := ![P\J,N\K,J∪K]
  let B : Fin 3→Finset (Finset ℕ) := ![U,V,{J∪K}]
  have hc : ∀ i:Fin 3,(B i).biUnion id=C i := by
    intro i
    fin_cases i <;> simp [C,B,hU,hV]
  have hb : ∀ i:Fin 3,(↑(B i):Set (Finset ℕ)).PairwiseDisjoint id := by
    intro i
    fin_cases i
    · simpa [B] using hUd
    · simpa [B] using hVd
    · simp [B]
  have hdp : ∀ n∈P,n∉N := fun n hn hm=>Finset.disjoint_left.mp hd hn hm
  have hcd : (↑(Finset.univ:Finset (Fin 3)):Set (Fin 3)).PairwiseDisjoint C := by
    intro i hi j hj hij
    apply Finset.disjoint_left.mpr
    intro n hn hm
    fin_cases i <;> fin_cases j <;> simp [C] at hn hm hij
    all_goals first
      | exact hij rfl
      | exact hdp n hn.1 hm.1
      | exact hdp n hm.1 hn.1
      | rcases hm with hm|hm
        · exact hn.2 hm
        · exact hdp n hn.1 (hK hm)
      | rcases hn with hn|hn
        · exact hm.2 hn
        · exact hdp n hm.1 (hK hn)
      | rcases hm with hm|hm
        · exact hdp n (hJ hm) hn.1
        · exact hn.2 hm
      | rcases hn with hn|hn
        · exact hdp n (hJ hn) hm.1
        · exact hm.2 hn
  obtain ⟨he,hdd⟩ := disjoint_row_partition Finset.univ C B hcd
    (fun i _=>hc i) (fun i _=>hb i)
  refine ⟨Finset.univ.biUnion B,?_,hdd,?_⟩
  · rw [he]
    ext n
    simp only [Finset.mem_biUnion,Finset.mem_univ,true_and,Finset.mem_union]
    constructor
    · rintro ⟨i,hi⟩
      fin_cases i <;> simp [C] at hi
      · exact Or.inl hi.1
      · exact Or.inr hi.1
      · exact hi.imp (fun hj=>hJ hj) (fun hk=>hK hk)
    · rintro (hp|hn)
      · by_cases hj:n∈J
        · exact ⟨2,by simp [C,hj]⟩
        · exact ⟨0,by simp [C,hp,hj]⟩
      · by_cases hk:n∈K
        · exact ⟨2,by simp [C,hk]⟩
        · exact ⟨1,by simp [C,hn,hk]⟩
  · intro H hH
    obtain ⟨i,hi,hHi⟩ := Finset.mem_biUnion.mp hH
    fin_cases i
    · have hh:H∈U := by simpa [B] using hHi
      refine Or.inr (Or.inl ⟨?_,hUp H hh⟩)
      intro n hn
      rw [←hU]
      exact Finset.mem_biUnion.mpr ⟨H,hh,hn⟩
    · have hh:H∈V := by simpa [B] using hHi
      refine Or.inr (Or.inr ⟨?_,hVp H hh⟩)
      intro n hn
      rw [←hV]
      exact Finset.mem_biUnion.mpr ⟨H,hh,hn⟩
    · have hh:H=J∪K := by simpa [B] using hHi
      subst H
      refine Or.inl ⟨Finset.Subset.rfl,?_⟩
      have h1:(J∪K)∩P=J := by
        ext n
        simp only [Finset.mem_inter,Finset.mem_union]
        constructor
        · rintro ⟨hj|hk,hp⟩
          · exact hj
          · exact (hdp n hp (hK hk)).elim
        · intro hj
          exact ⟨Or.inl hj,hJ hj⟩
      have h2:(J∪K)∩N=K := by
        ext n
        simp only [Finset.mem_inter,Finset.mem_union]
        constructor
        · rintro ⟨hj|hk,hn⟩
          · exact (hdp n (hJ hj) hn).elim
          · exact hk
        · intro hk
          exact ⟨Or.inr hk,hK hk⟩
      rwa [h1,h2]
#print axioms peeled_row_partition
end Erdos287
