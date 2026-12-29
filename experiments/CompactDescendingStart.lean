import CompactDescendingMass
import CompactBoundedMassStart
open scoped BigOperators
namespace Erdos287.FreeLayerLift.DescendingTopFamily
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem bounded_start (F:DescendingTopFamily) (B:ℕ) (e:ℕ→ℕ)
    (hlo:∀ p∈F.primes,90*p^(e p+1)<100*B) (hhi:∀ p∈F.primes,B<p^(e p+1)) (hB:1000≤B)
    (hm:bandMass (mandatoryBand ((B+4)/5) B)≤1)
    (hf:1≤bandMass ((Finset.Icc ((B+4)/5) B)\F.boundedPool e)):
    ∃ S⊆Finset.Icc ((B+4)/5) B,compactGapSafe S ((B+4)/5) B ∧ bandMass S≤1 ∧
      1≤bandMass S+1/(((B+4)/5:ℕ):ℚ) ∧ ∀ d∈F.boundedPool e,d-1∈S∧d+1∈S := by
  let A:ℕ:=(B+4)/5
  let M:=mandatoryBand A B
  let P:=F.boundedPool e
  let C:=Finset.Icc A B\P
  have hA:0<A:=by dsimp [A];omega
  have hAB:A≤B:=by dsimp [A];omega
  have hMC:M⊆C:=by
    intro d hd
    have hh:=Finset.mem_filter.mp hd
    refine Finset.mem_sdiff.mpr ⟨hh.1,?_⟩
    intro hP
    have hg:=F.bounded_pool_geometry B e hlo hhi hB d hP
    rcases hh.2 with ho|he|he
    · exact ho hg.2.2
    · omega
    · omega
  let V:=C\M
  have hdis:Disjoint M V:=Finset.disjoint_left.mpr (fun d hd hf=>(Finset.mem_sdiff.mp hf).2 hd)
  have hu:M∪V=C:=Finset.union_sdiff_of_subset hMC
  have hsum:bandMass C=bandMass M+bandMass V:=by rw [←hu];unfold bandMass;rw [Finset.sum_union hdis]
  have hw:∀ d∈V,0≤(1:ℚ)/d∧(1:ℚ)/d≤1/A:=by
    intro d hd
    have hd':=Finset.mem_Icc.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hd).1).1
    have ha:(0:ℚ)<A:=by exact_mod_cast hA
    have hb:(A:ℚ)≤d:=by exact_mod_cast hd'.1
    exact ⟨by positivity,one_div_le_one_div_of_le ha hb⟩
  obtain ⟨T,hT,h1,h2⟩:=greedy_rat_subset V (fun d=>(1:ℚ)/d) (1/A) (by positivity) hw (1-bandMass M)
    (by dsimp [M] at *;linarith) (by unfold bandMass at hsum;change 1≤bandMass C at hf;unfold bandMass at hf;unfold bandMass;linarith)
  let S:=M∪T
  have hMS:M⊆S:=Finset.subset_union_left
  have hSC:S⊆C:=Finset.union_subset hMC (hT.trans Finset.sdiff_subset)
  have hdisT:Disjoint M T:=hdis.mono_right hT
  have hmass:bandMass S=bandMass M+∑ d∈T,(1:ℚ)/d:=by unfold S bandMass;rw [Finset.sum_union hdisT]
  refine ⟨S,hSC.trans Finset.sdiff_subset,mandatory_gap A B hAB S hMS,?_,?_,?_⟩
  · rw [hmass];linarith
  · rw [hmass];linarith
  · intro d hd
    have hg:=F.bounded_pool_geometry B e hlo hhi hB d hd
    obtain ⟨k,hk⟩:=hg.2.2
    constructor <;> apply hMS <;> apply Finset.mem_filter.mpr <;> refine ⟨Finset.mem_Icc.mpr (by omega),Or.inl ?_⟩
    · intro he
      obtain ⟨l,hl⟩:=he
      omega
    · intro he
      obtain ⟨l,hl⟩:=he
      omega

#print axioms bounded_start
end Erdos287.FreeLayerLift.DescendingTopFamily
