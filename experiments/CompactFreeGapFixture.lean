import CompactFreeGapLift
import CompactFreeLayerFixture
import CompactPrimePole
open scoped BigOperators
namespace Erdos287.FreeLayerLift
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def exampleD : ℕ := (Finset.Icc 350 1600).lcm id
def protected13 : Finset ℕ := layer13.filter (fun d=>350<d∧d<1600)
theorem protected13_count:protected13.card=90 := by decide +kernel
theorem exampleD_val:exampleD.factorization 13=2 := by
  have hD:0<exampleD:=by
    unfold exampleD
    apply Nat.pos_of_ne_zero
    apply Finset.lcm_ne_zero_iff.mpr
    intro i hi
    change i≠0
    have hI : 350 ≤ i ∧ i ≤ 1600 := Finset.mem_Icc.mp hi
    omega
  have h169:13^2∣exampleD:=(show 13^2∣507 from by decide).trans (Finset.dvd_lcm (show 507∈Finset.Icc 350 1600 from by decide))
  have hlo:2≤exampleD.factorization 13:=((show Nat.Prime 13 from by decide).pow_dvd_iff_le_factorization hD.ne').mp h169
  have hhi:¬3≤exampleD.factorization 13:=by
    intro hh
    have hd:13^3∣exampleD:=((show Nat.Prime 13 from by decide).pow_dvd_iff_le_factorization hD.ne').mpr hh
    obtain ⟨d,hdI,hdv⟩:=Erdos287.CompactPole.prime_power_lcm_carrier (Finset.Icc 350 1600) 13 3
      (by decide) (by decide) (fun d hd=>by have :=Finset.mem_Icc.mp hd;omega) hd
    have hdd:13^3≤d:=Nat.le_of_dvd (by have :=Finset.mem_Icc.mp hdI;omega) hdv
    have hle:= (Finset.mem_Icc.mp hdI).2
    omega
  omega

/-- At most 78 unusable sites leave a gap-safe protected pool of
12 independent correction choices, when the surviving neighbors
are selected in the starting pattern. -/
theorem protected13_gap_lift (S F:Finset ℕ)
    (hS:S⊆Finset.Icc 350 1600) (hg:compactGapSafe S 350 1600)
    (hF:F.card≤78)
    (hprot:∀ d∈protected13\F,d-1∈S∧d+1∈S)
    (hN:(13:ℤ)∣∑ d∈S\(protected13\F),((exampleD/d:ℕ):ℤ)) :
    ∃ T⊆protected13\F,
      compactGapSafe ((S\(protected13\F))∪T) 350 1600 ∧
      (13:ℤ)^2∣∑ d∈(S\(protected13\F))∪T,((exampleD/d:ℕ):ℤ) := by
  let R:=fun _:ℕ=>protected13\F
  have hD:0<exampleD:=by
    unfold exampleD
    apply Nat.pos_of_ne_zero
    apply Finset.lcm_ne_zero_iff.mpr
    intro i hi
    change i≠0
    have hI : 350 ≤ i ∧ i ≤ 1600 := Finset.mem_Icc.mp hi
    omega
  have hu:(Finset.range 1).biUnion R=protected13\F:=by simp [R,Finset.range_one]
  have hcard:∀ i<1,13≤(R i).card+1:=by
    intro i hi
    have h:=Finset.card_sdiff_add_card_inter protected13 F
    have hh:(protected13∩F).card≤F.card:=Finset.card_le_card Finset.inter_subset_right
    rw [protected13_count] at h
    dsimp [R]
    omega
  have hR:∀ i<1,∀ d∈R i,0<d∧d∣exampleD∧d.factorization 13=1-i:=by
    intro i hi d hd
    have h0:i=0:=by omega
    subst i
    have hl: d∈layer13:=(Finset.mem_filter.mp (Finset.mem_sdiff.mp hd).1).1
    have hI:= (Finset.mem_filter.mp hl).1
    exact ⟨by have :=Finset.mem_Icc.mp hI;omega,Finset.dvd_lcm hI,by simpa using layer13_factor d hl⟩
  have hprotect:∀ i<1,∀ d∈R i,350<d∧d<1600∧d-1∈S∧d+1∈S:=by
    intro i hi d hd
    obtain ⟨_,h⟩:=Finset.mem_filter.mp (Finset.mem_sdiff.mp hd).1
    exact ⟨h.1,h.2,hprot d hd⟩
  have hh:=gap_safe_free_layer_lift S 350 1600 13 1 exampleD (by decide) hD exampleD_val R hS hg hcard hR hprotect (by rwa [hu])
  simpa only [hu,Nat.reduceAdd,Nat.cast_ofNat] using hh
#print axioms protected13_gap_lift
end Erdos287.FreeLayerLift
