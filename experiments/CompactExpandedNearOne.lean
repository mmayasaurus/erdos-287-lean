import CompactExpandedBandStart
open scoped BigOperators
namespace Erdos287.FreeLayerLift.Expanded
set_option maxHeartbeats 0

theorem bounded_near_one (B:ℕ) (e:ℕ→ℕ)
    (hpos:∀ p∈evenBasePrimes,0<e p) (hpw:∀ p∈evenBasePrimes,p^(e p)≤B)
    (hlo:∀ p∈evenBasePrimes,90*p^(e p+1)<100*B) (hhi:∀ p∈evenBasePrimes,B<p^(e p+1)) (hB:1000≤B)
    (hm:bandMass (mandatoryBand ((B+4)/5) B)≤1)
    (hf:1≤bandMass ((Finset.Icc ((B+4)/5) B)\boundedPool e)):
    ∃ S⊆Finset.Icc ((B+4)/5) B,compactGapSafe S ((B+4)/5) B ∧
      (∀ p∈evenBasePrimes,(p:ℤ)^(e p)∣∑ d∈S,((evenD B/d:ℕ):ℤ)) ∧
      |bandMass S-1|≤((1+∑ p∈evenBasePrimes,10*e p:ℕ):ℚ)/((B+4)/5:ℕ) := by
  obtain ⟨S,hS,hg,h1,h2,hprot⟩:=bounded_start B e hlo hhi hB hm hf
  obtain ⟨T,hT,hgT,hmod⟩:=bounded_joint_repair B e S hS hg hpos hpw hlo hhi hB hprot
  refine ⟨(S\boundedPool e)∪T,?_,hgT,hmod,?_⟩
  · apply Finset.union_subset (Finset.sdiff_subset.trans hS)
    intro d hd
    have h:=bounded_pool_geometry B e hlo hhi hB d (hT hd)
    exact Finset.mem_Icc.mpr ⟨h.1.le,h.2.1.le⟩
  have hdelta:=bounded_repair_mass B e S T hT hlo hhi hB
  rw [abs_le] at hdelta ⊢
  rw [Nat.cast_add, Nat.cast_one]
  have hn : (0:ℚ) ≤ 1 / (((B+4)/5:ℕ):ℚ) := by positivity
  rw [add_div]
  constructor <;> linarith

#print axioms bounded_near_one
end Erdos287.FreeLayerLift.Expanded
