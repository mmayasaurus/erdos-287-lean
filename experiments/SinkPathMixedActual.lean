import ClosedSinkExtension
import MixedBlockArithmetic
open scoped BigOperators
namespace Erdos287

/-- All changing sites represented by labels inside U ensure that
    the block-dependency graph does not leave U. -/
theorem mixed_edge_universe_closed {I:Type*} [DecidableEq I]
    (A B:Finset ℕ) (label:ℕ→I) (U:Finset I)
    (h:∀ n∈(A\B)∪(B\A),label n∈U) :
    EdgeClosed (blockEdge A B label) U := by
  intro u v hu he
  obtain ⟨t,ht,r,hr,ha,hu',hv⟩ := he
  exact hv ▸ h r (Finset.mem_union_right _ hr)

theorem all_blocks_restore_final {I:Type*} [DecidableEq I]
    (A B:Finset ℕ) (label:ℕ→I) (U:Finset I)
    (h:∀ n∈(A\B)∪(B\A),label n∈U) :
    mixedMask A B (mixedBlockSites A B label U)=B := by
  classical
  have he : mixedBlockSites A B label U=(A\B)∪(B\A) := by
    exact Finset.filter_eq_self.mpr h
  rw [he]
  ext n
  simp [mixedMask]
  tauto

/-- Existential construction of a sink-closed sequence of block
    moves from the empty move to every differing site, with
    exact gap and modular preservation at every closed prefix. -/
theorem mixed_sink_path_certificate {I G:Type*} [DecidableEq I] [AddCommGroup G]
    (A B:Finset ℕ) (a b:ℕ) (label:ℕ→I) (U:Finset I)
    (w:ℕ→G) (t:G)
    (hA:gapSafe A a b) (hB:gapSafe B a b)
    (hAI:A⊆Finset.Icc a b) (hBI:B⊆Finset.Icc a b)
    (hU:∀ n∈(A\B)∪(B\A),label n∈U)
    (hbase:∑ n∈A,w n=t)
    (hz:∀ i∈U,signedDelta A B w (mixedBlockSites A B label {i})=0) :
    (∃ L,SinkPath U (blockEdge A B label) ∅ L) ∧
    mixedMask A B (mixedBlockSites A B label U)=B ∧
    ∀ C⊆U,EdgeClosed (blockEdge A B label) C→
      gapSafe (mixedMask A B (mixedBlockSites A B label C)) a b ∧
      (∑ n∈mixedMask A B (mixedBlockSites A B label C),w n)=t := by
  have hclosed := mixed_edge_universe_closed A B label U hU
  refine ⟨sink_path_exists U _ hclosed ∅ (Finset.empty_subset _) (by
    intro u v hu he
    exact (Finset.notMem_empty u hu).elim),all_blocks_restore_final A B label U hU,?_⟩
  intro C hc hcc
  exact mixed_closed_blocks_pass A B a b label C w t hA hB hAI hBI hbase
    (fun i hi=>hz i (hc hi)) hcc

#print axioms mixed_sink_path_certificate
end Erdos287
