import JointPrimeProduct
import ProtectedPrimeDigitPool
import ProcessedLayerCount
import JointIntegerLogBound
open scoped BigOperators
namespace Erdos287

/-- Explicit invariant of the actual numeric repair. Each removed
low site is injected into a processed prime-power layer. -/
def protectedSweepState (P I F R:Finset ℕ) (h:ℕ→ℕ) (a M:ℕ) (k:ℕ→ℕ) : Prop :=
  (∀ p∈P,k p<h p) ∧
  (∀ q∈P,∀ i:ℕ,k q < i → i < h q → ∀ r∈P,∀ j:ℕ,0<j → j≤k r → r^j<q^i) ∧
  ∃ (G:Finset ℕ) (f:ℕ→ℕ×ℕ),
    G⊆I ∧ G⊆R ∧ Disjoint F G ∧ separatedHoles (F∪G) ∧ a∉F∪G ∧ M∉F∪G ∧
    (∀ n∈G, f n∈processedLayerSet P h k ∧ exactWatchedLayer P n (f n).1 (f n).2) ∧
    Set.InjOn f G ∧
    ∀ p∈P,p^(Nat.log p M-k p)∣∑ n∈I\(F∪G),Nat.lcmUpto M/n

/-- The state at the beginning of the sweep follows directly
from the verified high-mask initialization. -/
theorem protected_sweep_initial (P I F R:Finset ℕ) (h:ℕ→ℕ) (a M:ℕ)
    (hp:∀ p∈P,0<h p) (hsep:separatedHoles F) (haF:a∉F) (hMF:M∉F)
    (hpass:∀ p∈P,p^(Nat.log p M-(h p-1))∣∑ n∈I\F,Nat.lcmUpto M/n) :
    protectedSweepState P I F R h a M (fun p=>h p-1) := by
  classical
  refine ⟨fun p hp'=>by dsimp;have :=hp p hp';omega,?_,∅,fun _=>(0,0),by simp,by simp,by simp,?_,?_,?_,by simp,by simp,?_⟩
  · intro q hq i hi hhi r hr j hj hjk
    dsimp at hi
    omega
  · simpa using hsep
  · simpa using haF
  · simpa using hMF
  · simpa using hpass

/-- Once the maximal-layer induction terminates, the state
gives a genuine endpoint-retaining mask integral in all primes. -/
theorem protected_sweep_finish (P I F R:Finset ℕ) (h k:ℕ→ℕ) (a M:ℕ)
    (hI:I=Finset.Icc a M) (ha:a≤M)
    (hs:protectedSweepState P I F R h a M k) (hk:∀ p∈P,k p=0) :
    ∃ A⊆I,gapSafe A a M ∧ ∀ p∈P,p^Nat.log p M∣∑ n∈A,Nat.lcmUpto M/n := by
  obtain ⟨_,_,G,f,_,_,_,hsep,haF,hMF,_,_,hpass⟩:=hs
  refine ⟨I\(F∪G),Finset.sdiff_subset,?_,?_⟩
  · refine ⟨Finset.mem_sdiff.mpr ⟨by rw [hI];exact Finset.mem_Icc.mpr ⟨le_rfl,ha⟩,haF⟩,
      Finset.mem_sdiff.mpr ⟨by rw [hI];exact Finset.mem_Icc.mpr ⟨ha,le_rfl⟩,hMF⟩,?_⟩
    intro n hn hm
    by_cases hh:n∈F∪G
    · exact Or.inr (Finset.mem_sdiff.mpr ⟨by rw [hI];exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩,hsep n hh⟩)
    · exact Or.inl (Finset.mem_sdiff.mpr ⟨by rw [hI];exact Finset.mem_Icc.mpr ⟨hn,hm.le⟩,hh⟩)
  · intro p hp
    simpa [hk p hp] using hpass p hp
#print axioms protected_sweep_initial
#print axioms protected_sweep_finish
end Erdos287
