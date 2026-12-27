import SingleSiteCarryFixture
open scoped BigOperators
namespace Erdos287

/-- Moving any subset of the protected even reserve leaves the full
high-site assignment unchanged and preserves actual gap geometry. -/
theorem protected_even_gap_and_frozen (a b:ℕ) (H F B:Finset ℕ)
    (hab:a≤b) (hF:F⊆H) (hfI:F⊆Finset.Icc a b)
    (hend:a∉F∧b∉F) (hsep:separatedHoles F)
    (hB:B⊆safeEvenBaseline (Finset.Icc a b) H ∅ a b):
    gapSafe (Finset.Icc a b\(F∪B)) a b ∧
    (Finset.Icc a b\(F∪B))∩H=(Finset.Icc a b\F)∩H := by
  classical
  let U:=safeEvenBaseline (Finset.Icc a b) H ∅ a b
  have hp:=safe_even_baseline_properties (Finset.Icc a b) H ∅ F a b hF
  change U⊆Finset.Icc a b\F ∧ a∉U ∧ b∉U ∧ separatedHoles U ∧ _ at hp
  have hsep':separatedHoles (F∪B):=by
    intro i hi hi'
    rcases Finset.mem_union.mp hi with hh|hb
    · rcases Finset.mem_union.mp hi' with hh'|hb'
      · exact hsep i hh hh'
      · have hn: i+1-1∉F:=(hp.2.2.2.2 (i+1) (hB hb')).2.1
        exact hn (by simpa using hh)
    · rcases Finset.mem_union.mp hi' with hh'|hb'
      · exact (hp.2.2.2.2 i (hB hb)).2.2.1 hh'
      · exact hp.2.2.2.1 i (hB hb) (hB hb')
  constructor
  · refine ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl,hab⟩,?_⟩,
      Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨hab,le_rfl⟩,?_⟩,?_⟩
    · intro hn; exact (Finset.mem_union.mp hn).elim hend.1 (fun h=>hp.2.1 (hB h))
    · intro hn; exact (Finset.mem_union.mp hn).elim hend.2 (fun h=>hp.2.2.1 (hB h))
    · intro i hi hm
      by_cases hb:i∈F∪B
      · exact Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,fun h=>hsep' i hb h⟩)
      · exact Or.inl (Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨hi,hm.le⟩,hb⟩)
  · ext n
    simp only [Finset.mem_inter,Finset.mem_sdiff,Finset.mem_union]
    have hn:n∈B→n∉H:=fun h=>(hp.2.2.2.2 n (hB h)).1
    tauto

theorem actual_even_single_fractional (a b:ℕ) (H F:Finset ℕ)
    (hab:a≤b) (hF:F⊆H) (hfI:F⊆Finset.Icc a b)
    (hend:a∉F∧b∉F) (hsep:separatedHoles F)
    (t:ℚ)
    (hlo:gridMass (Finset.Icc a b\(F∪safeEvenBaseline (Finset.Icc a b) H ∅ a b))≤t)
    (hhi:t≤gridMass (Finset.Icc a b\F)):
    ∃ S T:Finset ℕ,∃ lam:ℚ,
      gapSafe S a b ∧ gapSafe T a b ∧
      S∩H=(Finset.Icc a b\F)∩H ∧ T∩H=(Finset.Icc a b\F)∩H ∧
      T⊆S ∧ (S\T).card≤1 ∧ 0≤lam ∧ lam≤1 ∧
      lam*gridMass S+(1-lam)*gridMass T=t:=by
  let U:=safeEvenBaseline (Finset.Icc a b) H ∅ a b
  have hU:U⊆Finset.Icc a b\F:=(safe_even_baseline_properties (Finset.Icc a b) H ∅ F a b hF).1
  exact protected_reserve_single_fractional (Finset.Icc a b) F U a b hU
    (fun B hB=>(protected_even_gap_and_frozen a b H F B hab hF hfI hend hsep hB).1)
    (fun S=>S∩H=(Finset.Icc a b\F)∩H)
    (fun B hB=>(protected_even_gap_and_frozen a b H F B hab hF hfI hend hsep hB).2)
    t hlo hhi
#print axioms protected_even_gap_and_frozen
#print axioms actual_even_single_fractional
end Erdos287
