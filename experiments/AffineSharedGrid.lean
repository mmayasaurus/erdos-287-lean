import AutomaticSharedGrids
open scoped BigOperators
namespace Erdos287
def gridMass (S : Finset ℕ) : ℚ := ∑ n∈S, (1:ℚ)/n

theorem grid_mass_den_dvd_lcm (S I : Finset ℕ) (hS:S⊆I) :
    (gridMass S).den ∣ I.lcm id := by
  unfold gridMass
  apply sum_den_dvd_common
  intro n hn
  have h:=Rat.den_dvd (1:ℤ) (n:ℤ)
  exact (by simpa [Rat.divInt_eq_div] using Int.natCast_dvd_natCast.mp h : ((1:ℚ)/n).den∣n).trans (Finset.dvd_lcm (hS hn))

/-- An affine test using the residual after subtracting known selected sites. -/
def affineMenu (F I R : Finset ℕ) : Finset (Finset ℕ) :=
  (((I\F)∩R).powerset).filter (fun A =>
     (1-gridMass F-gridMass A).den ∣ ((I\F)\R).lcm id)

theorem affine_menu_safe (S F I R:Finset ℕ) (hF:F⊆S) (hS:S⊆I)
    (hs:gridMass S=1) : (S\F)∩R∈affineMenu F I R := by
  classical
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_powerset.mpr ?_,?_⟩
  · exact Finset.inter_subset_inter (Finset.sdiff_subset_sdiff_left F hS) (Finset.Subset.refl _)
  · have h₁ := Finset.sum_sdiff (f:=fun n:ℕ=>(1:ℚ)/n) hF
    have h₂ := Finset.sum_sdiff (f:=fun n:ℕ=>(1:ℚ)/n) (Finset.inter_subset_left (s₁:=S\F) (s₂:=R))
    have he : (S\F)\((S\F)∩R)=(S\F)\R := by ext n; simp
    rw [he] at h₂
    have hz : 1-gridMass F-gridMass ((S\F)∩R)=gridMass ((S\F)\R) := by
      unfold gridMass at *
      linarith
    rw [hz]
    exact grid_mass_den_dvd_lcm _ _ (Finset.sdiff_subset_sdiff_left R (Finset.sdiff_subset_sdiff_left F hS))

def affineAllowed (F I R:Finset ℕ):Finset ℕ :=
    F ∪ ((I\F)\R) ∪ (affineMenu F I R).biUnion id

def affineRequired (F I R:Finset ℕ):Finset ℕ :=
    F ∪ (((I\F)∩R).filter (fun n=> ∀ A∈affineMenu F I R, n∈A))

theorem affine_allowed_safe (S F I R:Finset ℕ) (hF:F⊆S) (hS:S⊆I)
    (hs:gridMass S=1) : S⊆affineAllowed F I R := by
  classical
  have hm := affine_menu_safe S F I R hF hS hs
  intro n hn
  by_cases hf:n∈F
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ hf)
  · by_cases hr:n∈R
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨_,hm,Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hn,hf⟩,hr⟩⟩)
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hS hn,hf⟩,hr⟩))

theorem affine_required_safe (S F I R:Finset ℕ) (hF:F⊆S) (hS:S⊆I)
    (hs:gridMass S=1) : affineRequired F I R⊆S := by
  classical
  have hm := affine_menu_safe S F I R hF hS hs
  intro n hn
  rcases Finset.mem_union.mp hn with h|h
  · exact hF h
  · exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp ((Finset.mem_filter.mp h).2 _ hm)).1).1

def gapRequired (I:Finset ℕ) (a M:ℕ):Finset ℕ :=
  (Finset.Icc a M).filter (fun n=> n=a ∨ n=M ∨ (a<n ∧ n-1∉I) ∨ (n<M ∧ n+1∉I))

theorem gap_required_safe (S I:Finset ℕ) (a M:ℕ) (hS:S⊆I)
    (hg:gapSafe S a M) : gapRequired I a M⊆S := by
  intro n hn
  obtain ⟨hm,h⟩:=Finset.mem_filter.mp hn
  have hnm:=Finset.mem_Icc.mp hm
  rcases h with rfl|rfl|⟨hl,hn⟩|⟨hl,hn⟩
  · exact hg.1
  · exact hg.2.1
  · have := hg.2.2 (n-1) (by omega) (by omega)
    rcases this with h|h
    · exact False.elim (hn (hS h))
    · have e:n-1+1=n:=by omega
      rwa [e] at h
  · exact (hg.2.2 n hnm.1 hl).resolve_right (fun h=>hn (hS h))

def affineGapStep (a M:ℕ) (R:Finset ℕ) (st:Finset ℕ × Finset ℕ) : Finset ℕ × Finset ℕ :=
  let F:=st.1∪gapRequired st.2 a M
  (affineRequired F st.2 R,affineAllowed F st.2 R)

theorem affine_gap_step_safe (S:Finset ℕ) (a M:ℕ) (R:Finset ℕ) (st:Finset ℕ × Finset ℕ)
    (hF:st.1⊆S) (hI:S⊆st.2) (hs:gridMass S=1) (hg:gapSafe S a M) :
    (affineGapStep a M R st).1⊆S ∧ S⊆(affineGapStep a M R st).2 := by
  have hF' : st.1∪gapRequired st.2 a M⊆S := Finset.union_subset hF (gap_required_safe S st.2 a M hI hg)
  exact ⟨affine_required_safe S _ _ _ hF' hI hs,affine_allowed_safe S _ _ _ hF' hI hs⟩

#print axioms affine_menu_safe
#print axioms affine_gap_step_safe
end Erdos287
