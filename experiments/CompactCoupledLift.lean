import CompactCoupledTop
open scoped BigOperators
namespace Erdos287.FreeLayerLift
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem pool26_dis18 : Disjoint pool18 (top17∪top19) := by decide +kernel
theorem pool18_neighbors_outside : ∀ d∈pool18,d-1∉pool26∧d+1∉pool26 := by decide +kernel
theorem top17_19_dis : Disjoint top17 top19 := by decide +kernel
theorem top17_cross : ∀ d∈top17,Nat.Coprime 19 d:=by decide +kernel
theorem top19_cross : ∀ d∈top19,Nat.Coprime 17 d:=by decide +kernel

theorem w17_cross (d:ℕ) (hd:d∈top17) : (19:ℤ)∣((exampleD/d:ℕ):ℤ) := by
  have hc:=top17_cross d hd
  have hi:=pool26_inside d (Finset.mem_union_left _ (Finset.mem_union_right _ hd))
  have hdiv:d∣exampleD:=Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hi.1.le,hi.2.le⟩)
  have he:exampleD=d*(exampleD/d):=(Nat.mul_div_cancel' hdiv).symm
  have hm:19∣exampleD:=(show 19∣361 by decide).trans (Finset.dvd_lcm (show 361∈Finset.Icc 350 1600 from by decide))
  rw [he] at hm
  exact_mod_cast hc.dvd_of_dvd_mul_left hm

theorem w19_cross (d:ℕ) (hd:d∈top19) : (17:ℤ)∣((exampleD/d:ℕ):ℤ) := by
  have hc:=top19_cross d hd
  have hi:=pool26_inside d (Finset.mem_union_right _ hd)
  have hdiv:d∣exampleD:=Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hi.1.le,hi.2.le⟩)
  have he:exampleD=d*(exampleD/d):=(Nat.mul_div_cancel' hdiv).symm
  have hm:17∣exampleD:=(show 17∣578 by decide).trans (Finset.dvd_lcm (show 578∈Finset.Icc 350 1600 from by decide))
  rw [he] at hm
  exact_mod_cast hc.dvd_of_dvd_mul_left hm

theorem top17_actual_zmod (d:ℕ) (hd:d∈top17) :
    (((exampleD/d:ℕ):ℤ):ZMod 17)=(wt17 d:ZMod 17) := by
  have h:=top17_actual_weights d hd
  have hp:∀ d∈top17,0≤wt17 d:=by decide +kernel
  have hc:((exampleD/d%289:ℕ):ℤ)=((wt17 d).toNat:ℤ):=congrArg (fun n:ℕ=>(n:ℤ)) h
  rw [Int.toNat_of_nonneg (hp d hd)] at hc
  have hm:((exampleD/d:ℕ):ℤ)%289=wt17 d:=by exact_mod_cast hc
  have hm':((exampleD/d:ℕ):ℤ)%17=wt17 d%17:=by omega
  have hz:(17:ℤ)∣((exampleD/d:ℕ):ℤ)-wt17 d:=by omega
  have hz':(((((exampleD/d:ℕ):ℤ)-wt17 d):ℤ):ZMod 17)=0:=(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hz
  push_cast at hz'
  exact sub_eq_zero.mp hz'

theorem top17_sum_zmod (T:Finset ℕ) (hT:T⊆top17) :
    ((∑ d∈T,((exampleD/d:ℕ):ℤ)):ZMod 17)=∑ d∈T,(wt17 d:ZMod 17) := by
  push_cast
  exact Finset.sum_congr rfl (fun d hd=>top17_actual_zmod d (hT hd))

theorem top19_actual_zmod (d:ℕ) (hd:d∈top19) :
    (((exampleD/d:ℕ):ℤ):ZMod 19)=(wt19 d:ZMod 19) := by
  have h:=top19_actual_weights d hd
  have hp:∀ d∈top19,0≤wt19 d:=by decide +kernel
  have hc:((exampleD/d%361:ℕ):ℤ)=((wt19 d).toNat:ℤ):=congrArg (fun n:ℕ=>(n:ℤ)) h
  rw [Int.toNat_of_nonneg (hp d hd)] at hc
  have hm:((exampleD/d:ℕ):ℤ)%361=wt19 d:=by exact_mod_cast hc
  have hm':((exampleD/d:ℕ):ℤ)%19=wt19 d%19:=by omega
  have hz:(19:ℤ)∣((exampleD/d:ℕ):ℤ)-wt19 d:=by omega
  have hz':(((((exampleD/d:ℕ):ℤ)-wt19 d):ℤ):ZMod 19)=0:=(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hz
  push_cast at hz'
  exact sub_eq_zero.mp hz'

theorem top19_sum_zmod (T:Finset ℕ) (hT:T⊆top19) :
    ((∑ d∈T,((exampleD/d:ℕ):ℤ)):ZMod 19)=∑ d∈T,(wt19 d:ZMod 19) := by
  push_cast
  exact Finset.sum_congr rfl (fun d hd=>top19_actual_zmod d (hT hd))

theorem allowed_top_choices (N:ℤ) (h: (-(N:ZMod 17),-(N:ZMod 19))∈topPairs) :
    ∃ A⊆top17,∃ B⊆top19,(1445∈A∨1444∈B) ∧
      (17:ℤ)∣N+∑ d∈A,((exampleD/d:ℕ):ℤ) ∧
      (19:ℤ)∣N+∑ d∈B,((exampleD/d:ℕ):ℤ) := by
  obtain ⟨⟨A,B⟩,hAB,he⟩:=Finset.mem_image.mp h
  obtain ⟨hp,hedge⟩:=Finset.mem_filter.mp hAB
  obtain ⟨ha,hb⟩:=Finset.mem_product.mp hp
  have hA:=Finset.mem_powerset.mp ha
  have hB:=Finset.mem_powerset.mp hb
  have h1:=congrArg Prod.fst he
  have h2:=congrArg Prod.snd he
  refine ⟨A,hA,B,hB,hedge,?_,?_⟩
  · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    rw [Int.cast_add]
    have hsum:=top17_sum_zmod A hA
    push_cast
    have hs : (∑ d∈A,(((exampleD/d:ℕ):ℤ):ZMod 17))=∑ d∈A,(wt17 d:ZMod 17) := by exact Finset.sum_congr rfl (fun d hd=>top17_actual_zmod d (hA hd))
    calc
      _ = (N:ZMod 17)+∑ d∈A,(wt17 d:ZMod 17) := congrArg (fun x : ZMod 17 => (N:ZMod 17)+x) hs
      _ = 0 := by
        change (∑ d∈A,(wt17 d:ZMod 17))=-(N:ZMod 17) at h1
        rw [h1]
        abel
  · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    rw [Int.cast_add]
    have hsum:=top19_sum_zmod B hB
    push_cast
    have hs : (∑ d∈B,(((exampleD/d:ℕ):ℤ):ZMod 19))=∑ d∈B,(wt19 d:ZMod 19) := by exact Finset.sum_congr rfl (fun d hd=>top19_actual_zmod d (hB hd))
    calc
      _ = (N:ZMod 19)+∑ d∈B,(wt19 d:ZMod 19) := congrArg (fun x : ZMod 19 => (N:ZMod 19)+x) hs
      _ = 0 := by
        change (∑ d∈B,(wt19 d:ZMod 19))=-(N:ZMod 19) at h2
        rw [h2]
        abel

/-- Coupled first digits can be resolved jointly before independent
lower corrections. No initial divisibility by any base prime is assumed;
only membership in the actual feasible pair menu is required. -/
theorem coupled_three_repair (S:Finset ℕ)
    (hS:S⊆Finset.Icc 350 1600) (hg:compactGapSafe S 350 1600)
    (hleft:∀ d∈pool26,d-1∉pool26→d-1∈S)
    (hright:∀ d∈pool26,d+1∉pool26→d+1∈S)
    (hmenu: let N:ℤ:=∑ d∈S\pool26,((exampleD/d:ℕ):ℤ)
      (-(N:ZMod 17),-(N:ZMod 19))∈topPairs) :
    ∃ R⊆pool26,compactGapSafe ((S\pool26)∪R) 350 1600 ∧
      ∀ p∈rows3,(p:ℤ)^2∣∑ d∈(S\pool26)∪R,((exampleD/d:ℕ):ℤ) := by
  let N:ℤ:=∑ d∈S\pool26,((exampleD/d:ℕ):ℤ)
  obtain ⟨A,hA,B,hB,hedge,h17,h19⟩:=allowed_top_choices N hmenu
  let V:=A∪B
  have hV:V⊆pool26:=Finset.union_subset
    (hA.trans (Finset.subset_union_right.trans Finset.subset_union_left))
    (hB.trans Finset.subset_union_right)
  have h18:pool18⊆pool26:=Finset.subset_union_left.trans Finset.subset_union_left
  have hVS:Disjoint pool18 V:=pool26_dis18.mono_right (Finset.union_subset
    (hA.trans Finset.subset_union_left) (hB.trans Finset.subset_union_right))
  have hAB:Disjoint A B:=top17_19_dis.mono hA hB
  have hvsum:∑ d∈V,((exampleD/d:ℕ):ℤ)=(∑ d∈A,((exampleD/d:ℕ):ℤ))+(∑ d∈B,((exampleD/d:ℕ):ℤ)):=Finset.sum_union hAB
  let S':=(S\pool26)∪V
  have hS':S'⊆Finset.Icc 350 1600:=Finset.union_subset (Finset.sdiff_subset.trans hS)
    (fun d hd=>let hi:=pool26_inside d (hV hd);Finset.mem_Icc.mpr ⟨hi.1.le,hi.2.le⟩)
  have hg':compactGapSafe S' 350 1600:=one_edge_replace_gap S pool26 V 350 1600 1444 hS hg hV pool26_inside hleft hright pool26_only_edge
    (hedge.elim (fun h=>Or.inr (Finset.mem_union_left _ h)) (fun h=>Or.inl (Finset.mem_union_right _ h)))
  have hprot:∀ d∈pool18,d-1∈S'∧d+1∈S':=by
    intro d hd
    obtain ⟨hl,hr⟩:=pool18_neighbors_outside d hd
    exact ⟨Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hleft d (h18 hd) hl,hl⟩),
      Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hright d (h18 hd) hr,hr⟩)⟩
  have hS'dis:Disjoint S' pool18:=by
    rw [Finset.disjoint_left]
    intro d hd h18d
    rcases Finset.mem_union.mp hd with hs|hv
    · exact (Finset.mem_sdiff.mp hs).2 (h18 h18d)
    · exact Finset.disjoint_left.mp hVS h18d hv
  have hclean:S'\pool18=S':=Finset.sdiff_eq_self_of_disjoint hS'dis
  have hsum:∑ d∈S',((exampleD/d:ℕ):ℤ)=N+∑ d∈V,((exampleD/d:ℕ):ℤ):=Finset.sum_union
    (Finset.disjoint_left.mpr (fun d hd hv=>(Finset.mem_sdiff.mp hd).2 (hV hv)))
  have hN:∀ p∈rows3,p≠13→(p:ℤ)∣∑ d∈S'\pool18,((exampleD/d:ℕ):ℤ):=by
    intro p hp hn
    rw [hclean,hsum,hvsum]
    simp [rows3] at hp
    rcases hp with rfl|rfl|rfl
    · exact (hn rfl).elim
    · rw [←add_assoc]
      exact dvd_add h17 (Finset.dvd_sum (fun d hd=>w19_cross d (hB hd)))
    · have hc:(19:ℤ)∣∑ d∈A,((exampleD/d:ℕ):ℤ):=Finset.dvd_sum (fun d hd=>w17_cross d (hA hd))
      convert dvd_add h19 hc using 1 <;> ring
  obtain ⟨T,hT,hgT,hmod⟩:=enlarged_three_repair S' hS' hg' hprot hN
  rw [hclean] at hgT hmod
  refine ⟨V∪T,Finset.union_subset hV (hT.trans h18),?_,?_⟩
  · simpa [S',Finset.union_assoc] using hgT
  · simpa [S',Finset.union_assoc] using hmod
#print axioms allowed_top_choices
#print axioms coupled_three_repair
end Erdos287.FreeLayerLift
