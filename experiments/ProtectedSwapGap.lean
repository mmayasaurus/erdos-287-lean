import TriangularVariableRows
open scoped BigOperators
namespace Erdos287

def toggleSites (S T:Finset ℕ):Finset ℕ := (S\T)∪(T\S)

theorem toggle_sum_delta {G:Type*} [AddCommGroup G] (S T:Finset ℕ) (w:ℕ→G):
    (∑ d∈toggleSites S T,w d)=(∑ d∈S,w d)+
      ((∑ d∈T\S,w d)-(∑ d∈T∩S,w d)) := by
  classical
  have hd:Disjoint (S\T) (T\S):=Finset.disjoint_left.mpr (fun d ha hb=>(Finset.mem_sdiff.mp ha).2 (Finset.mem_sdiff.mp hb).1)
  have hsum:=Finset.sum_sdiff (f:=w) (Finset.inter_subset_left (s₁:=S) (s₂:=T))
  have he:S\(S∩T)=S\T:=by ext d;simp
  rw [he,Finset.inter_comm S T] at hsum
  unfold toggleSites
  rw [Finset.sum_union hd,←hsum]
  abel

/-- All even sites whose two odd neighbors are fixed selected can
be toggled without affecting the original gap-safe list. -/
theorem gap_safe_independent_toggle (a M:ℕ) (S T:Finset ℕ)
    (hS:S⊆Finset.Icc a M) (hg:gapSafe S a M)
    (hT:∀ d∈T,a<d∧d<M∧d%2=0∧d-1∈S∧d+1∈S):
    toggleSites S T⊆Finset.Icc a M∧gapSafe (toggleSites S T) a M := by
  classical
  have hsub:T⊆Finset.Icc a M:=by
    intro d hd
    exact Finset.mem_Icc.mpr ⟨(hT d hd).1.le,(hT d hd).2.1.le⟩
  have hkeep:∀ d∈S,d∉T→d∈toggleSites S T:=by
    intro d hd ht
    exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hd,ht⟩)
  have hodd:∀ d:ℕ,d%2=1→d∉T:=fun d h hd=>by have :=(hT d hd).2.2.1;omega
  refine ⟨Finset.union_subset (Finset.sdiff_subset.trans hS) (Finset.sdiff_subset.trans hsub),?_,?_,?_⟩
  · exact hkeep a hg.1 (fun hd=>lt_irrefl a (hT a hd).1)
  · exact hkeep M hg.2.1 (fun hd=>lt_irrefl M (hT M hd).2.1)
  · intro d hd hm
    by_cases h:d∈T
    · have hh:=hT d h
      exact Or.inr (hkeep (d+1) hh.2.2.2.2 (hodd _ (by omega)))
    · by_cases h':d+1∈T
      · have hh:=hT (d+1) h'
        have he:d+1-1=d:=by omega
        exact Or.inl (hkeep d (he ▸ hh.2.2.2.1) h)
      · exact (hg.2.2 d hd hm).imp (fun hd'=>hkeep d hd' h) (fun hd'=>hkeep (d+1) hd' h')

/-- The repaired set has its prescribed arithmetic rows, and the
actual gap condition is preserved from the original baseline. -/
theorem actual_triangular_gap_repair (n a M:ℕ) (G:Fin n→Type*)
    [∀ i,AddCommGroup (G i)] (P:Fin n→Finset ℕ) (A:Finset ℕ)
    (w:(i:Fin n)→ℕ→G i) (r:(i:Fin n)→G i)
    (hA:A⊆Finset.Icc a M) (hg:gapSafe A a M)
    (hgeo:∀ i,∀ d∈P i,a<d∧d<M∧d%2=0∧d-1∈A∧d+1∈A)
    (hdis:∀ i j,i≠j→Disjoint (P i) (P j))
    (htri:∀ i j,i<j→∀ d∈P j,w i d=0)
    (hfull:∀ i,∀ t:G i,∃ S⊆P i,∑ d∈S,w i d=t):
    ∃ T⊆Finset.univ.biUnion P,
      toggleSites A T⊆Finset.Icc a M ∧ gapSafe (toggleSites A T) a M ∧
      ∀ i,∑ d∈toggleSites A T,w i d=r i := by
  obtain ⟨T,hT,ht⟩:=triangular_dependent_toggle n G P A w
    (fun i=>r i-∑ d∈A,w i d) hdis htri hfull
  have hTgeo:∀ d∈T,a<d∧d<M∧d%2=0∧d-1∈A∧d+1∈A:=by
    intro d hd
    obtain ⟨i,_,hi⟩:=Finset.mem_biUnion.mp (hT hd)
    exact hgeo i d hi
  obtain ⟨hs',hg'⟩:=gap_safe_independent_toggle a M A T hA hg hTgeo
  refine ⟨T,hT,hs',hg',fun i=>?_⟩
  rw [toggle_sum_delta,ht i]
  abel
#print axioms toggle_sum_delta
#print axioms gap_safe_independent_toggle
#print axioms actual_triangular_gap_repair
end Erdos287
