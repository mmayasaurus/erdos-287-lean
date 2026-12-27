import EffectiveDensityGapTransfer
open scoped BigOperators
namespace Erdos287

/-- Interior multiples of K correspond to a consecutive cofactor
interval with at most two boundary sites lost. -/
def interiorCofactors (a M K:ℕ):Finset ℕ:=
    (Finset.Icc 1 (M/K)).filter (fun j=>a<K*j∧K*j<M)

theorem interior_cofactor_card_lower (a M K:ℕ) (hK:0<K):
    M/K≤(interiorCofactors a M K).card+a/K+1:=by
  classical
  let I:=Finset.Icc 1 (M/K)
  let J:=interiorCofactors a M K
  let L:=Finset.Icc 1 (a/K)
  let T:Finset ℕ:={M/K}
  have hsub:I\J⊆L∪T:=by
    intro j hj
    obtain ⟨hI,hJ⟩:=Finset.mem_sdiff.mp hj
    by_cases h:a<K*j
    · have hh:¬K*j<M:=fun h'=>hJ (Finset.mem_filter.mpr ⟨hI,h,h'⟩)
      have hu:j≤M/K:=(Finset.mem_Icc.mp hI).2
      have hm:K*j≤M:=by
        have h: j*K≤M:=(Nat.le_div_iff_mul_le hK).mp hu
        simpa [mul_comm] using h
      have he:K*j=M:=by omega
      have hj':j=M/K:=by
        rw [←he,Nat.mul_div_cancel_left _ hK]
      exact Finset.mem_union_right _ (by simpa [T] using hj')
    · have hh:j≤a/K:=(Nat.le_div_iff_mul_le hK).mpr (by simpa [mul_comm] using (le_of_not_gt h))
      exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hI).1,hh⟩)
  have hc: (I\J).card≤L.card+T.card:=(Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hJ:J⊆I:=Finset.filter_subset _ _
  rw [Finset.card_sdiff_of_subset hJ] at hc
  have he:J.card≤I.card:=Finset.card_le_card hJ
  simp [I,L,T,Nat.card_Icc] at hc he
  change M/K≤J.card+a/K+1
  omega

/-- Fixed margin condition stated in the scaled cofactor variables.
This avoids analytic claims about floors and permits exact use of
a finite rational or real density threshold. -/
theorem interior_reserve_density (a M K:ℕ) (c ε:ℝ)
    (hK:0<K) (h:((a/K:ℕ):ℝ)+1≤(1-c-2*ε)*((M/K:ℕ):ℝ)):
    (c+2*ε)*((M/K:ℕ):ℝ)≤((interiorCofactors a M K).card:ℝ):=by
  have hh:=interior_cofactor_card_lower a M K hK
  have hc:((M/K:ℕ):ℝ)≤(interiorCofactors a M K).card+((a/K:ℕ):ℝ)+1:=by exact_mod_cast hh
  linarith
#print axioms interior_cofactor_card_lower
#print axioms interior_reserve_density
end Erdos287
