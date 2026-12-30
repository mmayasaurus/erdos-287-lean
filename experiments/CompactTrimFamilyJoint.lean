import CompactTrimFamilyLift
import CompactMixedTarget
open scoped BigOperators
namespace Erdos287.FreeLayerLift.TrimFamily
set_option maxHeartbeats 0
set_option maxRecDepth 100000
variable {B:ℕ} {I:Finset ℕ} {R:ℕ→ℕ}

theorem joint_target (F:TrimFamily B I R) (z:ℚ) (hB:1000≤B)
    (hP:∀ q∈I,q.Prime∧q≤B∧R q≤Nat.log q B)
    (hZ:∀ d∈I.biUnion (fun q=>multiTopTrim ((B+4)/5) B q (R q)),(B+4)/5<d∧d<B)
    (hsepZ:∀ d∈I.biUnion (fun q=>multiTopTrim ((B+4)/5) B q (R q)),d+1∉I.biUnion (fun q=>multiTopTrim ((B+4)/5) B q (R q)))
    (hm:bandMass (mandatoryBand ((B+4)/5) B)+2*(((I.biUnion F.row)∪I.biUnion (fun q=>multiTopTrim ((B+4)/5) B q (R q))).card:ℚ)/((B+4)/5:ℕ)≤z)
    (hf:z≤bandMass (Finset.Icc ((B+4)/5) B\((I.biUnion F.row)∪I.biUnion (fun q=>multiTopTrim ((B+4)/5) B q (R q))))):
    ∃ S⊆Finset.Icc ((B+4)/5) B,compactGapSafe S ((B+4)/5) B∧
      (∀ q∈I,(q:ℤ)^Nat.log q B∣∑ d∈S,((evenD B/d:ℕ):ℤ))∧
        |bandMass S-z|≤(1+((I.biUnion F.row).card:ℚ))/((B+4)/5:ℕ) := by
  let A:ℕ:=(B+4)/5
  let O:=I.biUnion F.row
  let Z:=I.biUnion (fun q=>multiTopTrim A B q (R q))
  let V:=O∪Z
  have hprime:∀ p∈I,p.Prime:=fun p hp=>(hP p hp).1
  have hO:∀ d∈O,A<d∧d<B∧Even d∧d∉Z∧d∉I.biUnion (fun q=>trimNeighborPool A B q (R q)):=by
    intro d hd
    obtain ⟨p,hp,hd⟩:=Finset.mem_biUnion.mp hd
    have hh:=F.row_geometry p hp d hd hprime
    exact ⟨hh.1,hh.2.1,hh.2.2.1,hh.2.2.2.2.2.1,hh.2.2.2.2.2.2⟩
  have hV:∀ d∈V,A<d∧d<B:=by
    intro d hd
    rcases Finset.mem_union.mp hd with h|h
    · exact ⟨(hO d h).1,(hO d h).2.1⟩
    · exact hZ d h
  have hsep:∀ d∈V,d+1∉V:=by
    intro d hd hn
    rcases Finset.mem_union.mp hd with ho|hz <;> rcases Finset.mem_union.mp hn with ho'|hz'
    · have h1:2∣d:=even_iff_two_dvd.mp (hO d ho).2.2.1
      have h2:2∣d+1:=even_iff_two_dvd.mp (hO (d+1) ho').2.2.1
      omega
    · obtain ⟨q,hq,hqd⟩:=Finset.mem_biUnion.mp hz'
      have hn:(d+1)-1=d:=by omega
      exact (hO d ho).2.2.2.2 (Finset.mem_biUnion.mpr ⟨q,hq,Finset.mem_union_right _ (Finset.mem_image.mpr ⟨d+1,hqd,hn⟩)⟩)
    · obtain ⟨q,hq,hqd⟩:=Finset.mem_biUnion.mp hz
      exact (hO (d+1) ho').2.2.2.2 (Finset.mem_biUnion.mpr ⟨q,hq,Finset.mem_union_left _ (Finset.mem_image.mpr ⟨d,hqd,rfl⟩)⟩)
    · exact hsepZ d hz hz'
  obtain ⟨S,hS,hg,hm1,hm2,hprot⟩:=mixed_start_target A B V z (by dsimp [A];omega) (by dsimp [A];omega) hV hsep hm hf
  have hSF:S⊆Finset.Icc A B:=hS.trans Finset.sdiff_subset
  let w:ℕ→ℤ:=fun d=>((evenD B/d:ℕ):ℤ)
  have htrim:∀ q∈I,∀ d∈Finset.Icc A B,d∉Z→(q:ℤ)^R q∣w d:=by
    intro q hq d hd hn
    exact multi_top_trim_divisor A B q (R q) d (hP q hq).1 (by dsimp [A];omega)
      (hP q hq).2.1 (hP q hq).2.2 hd (fun h=>hn (Finset.mem_biUnion.mpr ⟨q,hq,h⟩))
  obtain ⟨T,hT,hg',hmod⟩:=trimmed_descending_gap_lift S I F.row A B w (fun p=>(p:ℤ)^Nat.log p B) (fun p=>(p:ℤ)^R p)
    hSF hg
    (fun q hq d hd=>htrim q hq d (hSF hd) (fun hz=>(Finset.mem_sdiff.mp (hS hd)).2 (Finset.mem_union_right _ hz)))
    (fun q hq p hp d hd=>by
      have h:=hO d (Finset.mem_biUnion.mpr ⟨p,hp,hd⟩)
      exact htrim q hq d (Finset.mem_Icc.mpr ⟨h.1.le,h.2.1.le⟩) h.2.2.2.1)
    (fun d hd=>⟨(hO d hd).1,(hO d hd).2.1,hprot d (Finset.mem_union_left _ hd)⟩)
    (fun d hd hn=>hsep d (Finset.mem_union_left _ hd) (Finset.mem_union_left _ hn))
    (by
      intro p hp q hq hn
      rw [Finset.disjoint_left]
      intro d hd hd'
      rcases lt_or_gt_of_ne hn with h|h
      · exact (F.row_geometry p hp d hd hprime).2.2.2.2.1 q hq h (F.row_geometry q hq d hd' hprime).2.2.2.1
      · exact (F.row_geometry q hq d hd' hprime).2.2.2.2.1 p hp h (F.row_geometry p hp d hd hprime).2.2.2.1)
    (fun p hp q hq h d hd=>F.cross_divisor p q hp hq h hP hB d hd)
    (fun p hp N hN=>F.row_lift p hp hP N hN)
  have hS':(S\O)∪T⊆Finset.Icc A B:=Finset.union_subset (Finset.sdiff_subset.trans hSF) (fun d hd=>Finset.mem_Icc.mpr ⟨(hO d (hT hd)).1.le,(hO d (hT hd)).2.1.le⟩)
  refine ⟨(S\O)∪T,hS',hg',hmod,?_⟩
  have hdelta:=mixed_repair_mass S O T A (by dsimp [A];omega) hT (fun x hx=>(hO x hx).1.le)
  rw [abs_le] at hdelta ⊢
  rw [add_div]
  constructor <;> linarith
#print axioms joint_target
end Erdos287.FreeLayerLift.TrimFamily
