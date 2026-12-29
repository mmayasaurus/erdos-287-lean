import CompactFreeLayerLift
open scoped BigOperators
namespace Erdos287.FreeLayerLift
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def layer13 : Finset ℕ := (Finset.Icc 350 1600).filter (fun d=>d%13=0 ∧ d%169≠0)
theorem layer13_count : layer13.card=90 := by decide +kernel
theorem layer13_factor : ∀ d∈layer13,d.factorization 13=1 := by
  intro d hd
  obtain ⟨hdI,hdiv,hndiv⟩:=Finset.mem_filter.mp hd
  have hpos:0<d:=by have :=Finset.mem_Icc.mp hdI;omega
  have h1:1≤d.factorization 13:=(show Nat.Prime 13 from by decide).pow_dvd_iff_le_factorization hpos.ne' |>.mp
      (by simpa using Nat.dvd_of_mod_eq_zero hdiv)
  have h2:¬2≤d.factorization 13:=by
    intro hh
    have h:= (show Nat.Prime 13 from by decide).pow_dvd_iff_le_factorization hpos.ne' |>.mpr hh
    exact hndiv (Nat.mod_eq_zero_of_dvd (by simpa using h))
  omega

/-- Any at-most-78 deleted free choices still leave enough unit digits. -/
theorem layer13_robust (F:Finset ℕ) (hF:F.card≤78) (w:ℕ→ZMod 13)
    (hw:∀ n∈layer13,w n≠0) (r:ZMod 13) :
    ∃ T⊆layer13\F,(∑ n∈T,w n)=r := by
  apply free_residue_cover 13 (by decide)
  · intro n hn
    exact hw n (Finset.mem_sdiff.mp hn).1
  · have h:=Finset.card_sdiff_add_card_inter layer13 F
    have hh:(layer13∩F).card≤F.card:=Finset.card_le_card Finset.inter_subset_right
    rw [layer13_count] at h
    omega

#print axioms layer13_count
#print axioms layer13_factor
#print axioms layer13_robust
end Erdos287.FreeLayerLift
