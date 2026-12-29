import CompactDescendingStart
open scoped BigOperators
namespace Erdos287.FreeLayerLift.DescendingTopFamily
set_option maxHeartbeats 0

theorem bounded_near_one (F:DescendingTopFamily) (B:ℕ) (e:ℕ→ℕ)
    (hpos:∀ p∈F.primes,0<e p) (hpw:∀ p∈F.primes,p^(e p)≤B)
    (hlo:∀ p∈F.primes,90*p^(e p+1)<100*B) (hhi:∀ p∈F.primes,B<p^(e p+1)) (hB:1000≤B)
    (hm:bandMass (mandatoryBand ((B+4)/5) B)≤1)
    (hf:1≤bandMass ((Finset.Icc ((B+4)/5) B)\F.boundedPool e)):
    ∃ S⊆Finset.Icc ((B+4)/5) B,compactGapSafe S ((B+4)/5) B ∧
      (∀ p∈F.primes,(p:ℤ)^(e p)∣∑ d∈S,((Erdos287.FreeLayerLift.evenD B/d:ℕ):ℤ)) ∧
      |bandMass S-1|≤((1+∑ p∈F.primes,F.cap*e p:ℕ):ℚ)/((B+4)/5:ℕ) := by
  obtain ⟨S,hS,hg,h1,h2,hprot⟩:=F.bounded_start B e hlo hhi hB hm hf
  obtain ⟨T,hT,hgT,hmod⟩:=F.bounded_joint_repair B e S hS hg hpos hpw hlo hhi hB hprot
  refine ⟨(S\F.boundedPool e)∪T,?_,hgT,hmod,?_⟩
  · apply Finset.union_subset (Finset.sdiff_subset.trans hS)
    intro d hd
    have h:=F.bounded_pool_geometry B e hlo hhi hB d (hT hd)
    exact Finset.mem_Icc.mpr ⟨h.1.le,h.2.1.le⟩
  have hdelta:=F.bounded_repair_mass B e S T hT hlo hhi hB
  rw [abs_le] at hdelta ⊢
  rw [Nat.cast_add, Nat.cast_one]
  have hn : (0:ℚ) ≤ 1 / (((B+4)/5:ℕ):ℚ) := by positivity
  rw [add_div]
  constructor <;> linarith

#print axioms bounded_near_one
end Erdos287.FreeLayerLift.DescendingTopFamily
