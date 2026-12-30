import CompactDyadicCombined
import CompactMixedTarget
open scoped BigOperators
namespace Erdos287.FreeLayerLift
set_option maxHeartbeats 0

/-- Treat the entire costly top dyadic band and the available lower
dyadic sites as reserved during the initial mass construction. Odd
row repairs and the final dyadic pass then operate independently. -/
theorem dyadic_joint_target (A B e R M:ℕ) (z:ℚ) (I:Finset ℕ) (U:ℕ→Finset ℕ)
    (d:ℕ→ℕ) (hA:0<A) (hAB:A≤B) (hB:2^e≤B) (hB':B<2^(e+1)) (he:0<e) (hR:R≤e)
    (hP:∀ q∈I,q.Prime∧3≤q)
    (hodd:∀ q∈I,∀ x∈U q,A<x∧x<B∧x∉dyadicTrim A B e R)
    (hdy:∀ j,0<j→j≤e-R→ A<d j∧d j<B∧2≤d j∧(d j).factorization 2=j ∧
      (∀ q∈I,¬q∣d j) ∧ d j∉dyadicTrim A B e R)
    (hdis:∀ i∈I,∀ j∈I,i≠j→Disjoint (U i) (U j))
    (hcross:∀ i∈I,∀ j∈I,j < i →∀ x∈U j,(i:ℤ)^(Nat.log i B)∣((evenD B/x:ℕ):ℤ))
    (hmenu:∀ i∈I,∀ N:ℤ,∃ T⊆U i,(i:ℤ)^(Nat.log i B)∣N+∑ x∈T,((evenD B/x:ℕ):ℤ))
    (hdyDis:Disjoint (I.biUnion U) ((Finset.Icc 1 (e-R)).image d))
    (htrimInterior:∀ x∈dyadicTrim A B e R,A<x∧x<B)
    (hsep:∀ x∈((I.biUnion U)∪((Finset.Icc 1 (e-R)).image d))∪dyadicTrim A B e R,
      x+1∉((I.biUnion U)∪((Finset.Icc 1 (e-R)).image d))∪dyadicTrim A B e R)
    (hm:bandMass (mandatoryBand A B)+2*((((I.biUnion U)∪((Finset.Icc 1 (e-R)).image d))∪dyadicTrim A B e R).card:ℚ)/A≤z)
    (hf:z≤bandMass (Finset.Icc A B\(((I.biUnion U)∪((Finset.Icc 1 (e-R)).image d))∪dyadicTrim A B e R))):
    ∃ S⊆Finset.Icc A B,compactGapSafe S A B ∧
      (2:ℤ)^e∣∑ x∈S,((evenD B/x:ℕ):ℤ) ∧
      (∀ q∈I,(q:ℤ)^(Nat.log q B)∣∑ x∈S,((evenD B/x:ℕ):ℤ)) ∧
      |bandMass S-z|≤(1+((I.biUnion U).card:ℚ)+((e-R:ℕ):ℚ))/A := by
  let O:=I.biUnion U
  let L:Finset ℕ:=(Finset.Icc 1 (e-R)).image d
  let Z:=dyadicTrim A B e R
  let V:=O∪L∪Z
  have hOV:O⊆V:=Finset.subset_union_left.trans Finset.subset_union_left
  have hLV:L⊆V:=Finset.subset_union_right.trans Finset.subset_union_left
  have hVV:∀ x∈V,A<x∧x<B:=by
    intro x hx
    rcases Finset.mem_union.mp hx with h|h
    · rcases Finset.mem_union.mp h with h|h
      · obtain ⟨p,hp,hd⟩:=Finset.mem_biUnion.mp h
        exact ⟨(hodd p hp x hd).1,(hodd p hp x hd).2.1⟩
      · obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp h
        have h:=Finset.mem_Icc.mp hj
        exact ⟨(hdy j (by omega) h.2).1,(hdy j (by omega) h.2).2.1⟩
    · exact htrimInterior x h
  obtain ⟨S,hS,hg,h1,h2,hprot⟩:=mixed_start_target A B V z hA hAB hVV hsep hm hf
  have hS':S⊆Finset.Icc A B:=hS.trans Finset.sdiff_subset
  let w:ℕ→ℤ:=fun x=>((evenD B/x:ℕ):ℤ)
  obtain ⟨T,hT,hgT,hmod⟩:=descending_menu_gap_lift S I U A B w (fun q=>(q:ℤ)^(Nat.log q B)) hS' hg
    (fun x hx=>⟨(hVV x (hOV hx)).1,(hVV x (hOV hx)).2,hprot x (hOV hx)⟩)
    (fun x hx hn=>hsep x (hOV hx) (hOV hn)) hdis hcross hmenu
  let S1:Finset ℕ:=(S\O)∪T
  have hS1:S1⊆Finset.Icc A B:=by
    apply Finset.union_subset (Finset.sdiff_subset.trans hS')
    exact fun x hx=>Finset.mem_Icc.mpr ⟨(hVV x (hOV (hT hx))).1.le,(hVV x (hOV (hT hx))).2.le⟩
  have hno:∀ x∈S1,x∉Z:=by
    intro x hx hz
    rcases Finset.mem_union.mp hx with hh|hh
    · exact (Finset.mem_sdiff.mp (hS (Finset.mem_sdiff.mp hh).1)).2 (Finset.mem_union_right _ hz)
    · obtain ⟨p,hp,hh⟩:=Finset.mem_biUnion.mp (hT hh)
      exact (hodd p hp x hh).2.2 hz
  have hprot1:∀ x∈L,x-1∈S1∧x+1∈S1:=by
    intro x hx
    have h:=hprot x (hLV hx)
    have h1:x-1∉O:=by
      intro hh
      have hx' := (hVV x (hLV hx)).1
      have he:x-1+1=x:=by omega
      exact hsep (x-1) (hOV hh) (he.symm ▸ hLV hx)
    have h2:x+1∉O:=fun hh=>hsep x (hLV hx) (hOV hh)
    exact ⟨Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨h.1,h1⟩),Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨h.2,h2⟩)⟩
  obtain ⟨S',hS',hg',hd',hp',herr⟩:=dyadic_finish A B e R M S1 I d hB hB' he hR hA hS1 hgT hno
    (fun j hj hj'=>by
      have hh:=hdy j hj hj'
      have hx:d j∈L:=Finset.mem_image.mpr ⟨j,Finset.mem_Icc.mpr ⟨by omega,hj'⟩,rfl⟩
      exact ⟨hh.1,hh.2.1,hh.2.2.1,hh.2.2.2.1,hh.2.2.2.2.1,hprot1 _ hx⟩) hP hmod
  refine ⟨S',hS',hg',hd',hp',?_⟩
  have hdelta:=mixed_repair_mass S O T A hA hT (fun x hx=>(hVV x (hOV hx)).1.le)
  change |bandMass S1-bandMass S|≤(O.card:ℚ)/A at hdelta
  rw [abs_le] at herr hdelta ⊢
  rw [add_div,add_div]
  constructor <;> linarith
#print axioms dyadic_joint_target
end Erdos287.FreeLayerLift
