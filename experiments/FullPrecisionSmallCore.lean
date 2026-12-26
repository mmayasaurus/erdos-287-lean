import HighSmallCoreTheorem
open scoped BigOperators
namespace Erdos287

/-- Complement the selected high mask, expressing exactly the
same high test in terms of its omitted sites. -/
theorem high_complement_test (H:Finset ℕ) (P:Finset ℕ) (m w:ℕ→ℕ) (a M:ℕ) :
    (∃ F⊆H,a∉F ∧ M∉F ∧ separatedHoles F ∧ ∀ p∈P,m p∣∑ n∈H\F,w n) ↔
    (∃ S⊆H,a∉H\S ∧ M∉H\S ∧ separatedHoles (H\S) ∧ ∀ p∈P,m p∣∑ n∈S,w n) := by
  classical
  constructor
  · rintro ⟨F,hF,ha,hM,hsep,hpass⟩
    have he:H\(H\F)=F:=by
      ext n
      simp only [Finset.mem_sdiff]
      constructor
      · tauto
      · intro hn
        exact ⟨hF hn,fun h=>h.2 hn⟩
    exact ⟨H\F,Finset.sdiff_subset,by rw [he];exact ha,by rw [he];exact hM,by rw [he];exact hsep,hpass⟩
  · rintro ⟨S,hS,ha,hM,hsep,hpass⟩
    have he:H\(H\S)=S:=by
      ext n
      simp only [Finset.mem_sdiff]
      constructor
      · tauto
      · intro hn
        exact ⟨hS hn,fun h=>h.2 hn⟩
    exact ⟨H\S,Finset.sdiff_subset,ha,hM,hsep,by rw [he];exact hpass⟩

/-- Exact full-precision simultaneous feasibility, reduced to
polynomially many sites for the coupled test. The sparse witness
budget applies to the restored full mask. -/
theorem full_precision_small_core (P:Finset ℕ) (a M K A:ℕ)
    (ha:0<a) (hwide:2*a<M) (hP:∀ p∈P,p.Prime) (hPne:P.Nonempty)
    (hA:∀ p∈P,4*p*P.card≤A)
    (hK:(64*A*P.card)^2≤K) (hKexp:16*A*2^P.card≤K)
    (hMK:16*P.card*K*A≤M) (hM:K*K<M) :
    ∃ h:ℕ→ℕ,
      let I:=Finset.Icc a M
      let Q:=fun p=>p^h p
      let H:=highCarrierSupport I P Q
      ∃ C⊆H,∃ t:ℕ→ℕ,
        let T:=C∪P.biUnion (fun p=>(highRow I Q p).filter (fun n=>p^t p∣n))
        T.card≤(2*P.card*(P.card-1)+2)+∑ p∈P,4*(p+2*P.card+1) ∧
        ((∃ S⊆I,gapSafe S a M ∧
          (∀ p∈P,p^Nat.log p M∣∑ n∈S,Nat.lcmUpto M/n) ∧
          (I\S).card≤P.card*K+∑ p∈P,(h p-1)) ↔
         (∃ U⊆C,(a∈H→a∈U) ∧ (M∈H→M∈U) ∧
          (∀ n∈C,n+1∈C→n∈U ∨ n+1∈U) ∧
          ∀ p∈P,∃ V⊆(highRow I Q p).filter (fun n=>p^t p∣n)\C,
            p^(Nat.log p M+1-t p)∣∑ n∈(U∩highRow I Q p)∪V,Nat.lcmUpto M/n)) := by
  classical
  obtain ⟨h,hh⟩:=joint_sieved_cutoff_exists P M K A hP hPne hA hK hMK
  obtain ⟨C,hC,t,hcard,hcore⟩:=high_small_core_theorem P h a M K ha hwide hM
    (fun p hp=>⟨(hh p hp).1,(hh p hp).2.1,(hh p hp).2.2.1,(hh p hp).2.2.2.1⟩)
  have hbase:=joint_sieved_sparse_feasibility P h a M K A ha hwide hh hA hK hKexp hMK
  dsimp only at hbase hcore
  have hcomp:=high_complement_test (highCarrierSupport (Finset.Icc a M) P (fun p=>p^h p)) P (fun p=>p^(Nat.log p M-h p+1)) (fun n=>Nat.lcmUpto M/n) a M
  have he:∀ p∈P,Nat.log p M-h p+1=Nat.log p M+1-h p:=by
    intro p hp;have h: h p≤Nat.log p M:=(hh p hp).2.2.1;omega
  have hcompat:(∃ S⊆highCarrierSupport (Finset.Icc a M) P (fun p=>p^h p),
      a∉highCarrierSupport (Finset.Icc a M) P (fun p=>p^h p)\S ∧
      M∉highCarrierSupport (Finset.Icc a M) P (fun p=>p^h p)\S ∧
      separatedHoles (highCarrierSupport (Finset.Icc a M) P (fun p=>p^h p)\S) ∧
      ∀ p∈P,p^(Nat.log p M-h p+1)∣∑ n∈S,Nat.lcmUpto M/n) ↔
      (∃ S⊆highCarrierSupport (Finset.Icc a M) P (fun p=>p^h p),
      a∉highCarrierSupport (Finset.Icc a M) P (fun p=>p^h p)\S ∧
      M∉highCarrierSupport (Finset.Icc a M) P (fun p=>p^h p)\S ∧
      separatedHoles (highCarrierSupport (Finset.Icc a M) P (fun p=>p^h p)\S) ∧
      ∀ p∈P,p^(Nat.log p M+1-h p)∣∑ n∈S,Nat.lcmUpto M/n) := by
    constructor
    · rintro ⟨S,hS,ha,hm,hsep,hpass⟩
      exact ⟨S,hS,ha,hm,hsep,fun p hp=>by rw [←he p hp];exact hpass p hp⟩
    · rintro ⟨S,hS,ha,hm,hsep,hpass⟩
      exact ⟨S,hS,ha,hm,hsep,fun p hp=>by rw [he p hp];exact hpass p hp⟩
  exact ⟨h,C,hC,t,hcard,hbase.trans (hcomp.trans (hcompat.trans hcore))⟩
#print axioms high_complement_test
#print axioms full_precision_small_core
end Erdos287
