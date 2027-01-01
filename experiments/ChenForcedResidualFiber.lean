import ChenResidualCrossFiberCount
open scoped BigOperators
namespace Erdos287
open Classical
noncomputable section
/-- Fixing a demanded neighbor set is an exact bijection between
the constrained target fiber and a smaller residual target fiber. -/
theorem forced_residual_fiber (V D:Finset ℕ) (w:ℕ→ℚ) (z:ℚ) (hD:D⊆V):
    (reciprocalMassFiber V w z).filter (fun B=>D⊆B) =
      (reciprocalMassFiber (V\D) w (z-∑ n∈D,w n)).image (fun R=>D∪R) := by
  ext B
  constructor
  · intro hB
    obtain ⟨hm,hDB⟩:=Finset.mem_filter.mp hB
    obtain ⟨hBV,hmass⟩:=Finset.mem_filter.mp hm
    have hsub:=Finset.mem_powerset.mp hBV
    have hp:D∪(B\D)=B:=by
      ext n
      simp only [Finset.mem_union,Finset.mem_sdiff]
      constructor
      · rintro (h|⟨h,_⟩)
        · exact hDB h
        · exact h
      · intro hn
        by_cases hd:n∈D
        · exact Or.inl hd
        · exact Or.inr ⟨hn,hd⟩
    have hd:Disjoint D (B\D):=by
      apply Finset.disjoint_left.mpr
      intro n hn h
      exact (Finset.mem_sdiff.mp h).2 hn
    have hs:(∑ n∈D,w n)+(∑ n∈B\D,w n)=z:=by
      rw [←Finset.sum_union hd,hp]
      exact hmass
    refine Finset.mem_image.mpr ⟨B\D,?_,hp⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powerset.mpr ?_,by linarith⟩
    intro n hn
    obtain ⟨hn,hnd⟩:=Finset.mem_sdiff.mp hn
    exact Finset.mem_sdiff.mpr ⟨hsub hn,hnd⟩
  · intro hB
    obtain ⟨R,hR,rfl⟩:=Finset.mem_image.mp hB
    obtain ⟨hRV,hs⟩:=Finset.mem_filter.mp hR
    have hsub:=Finset.mem_powerset.mp hRV
    have hd:Disjoint D R:=by
      apply Finset.disjoint_left.mpr
      intro n hn h
      exact (Finset.mem_sdiff.mp (hsub h)).2 hn
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_,?_⟩,Finset.subset_union_left⟩
    · exact Finset.union_subset hD (fun n hn=>(Finset.mem_sdiff.mp (hsub hn)).1)
    · rw [Finset.sum_union hd,hs]
      ring

theorem forced_residual_fiber_card (V D:Finset ℕ) (w:ℕ→ℚ) (z:ℚ) (hD:D⊆V):
    ((reciprocalMassFiber V w z).filter (fun B=>D⊆B)).card =
      (reciprocalMassFiber (V\D) w (z-∑ n∈D,w n)).card := by
  rw [forced_residual_fiber V D w z hD]
  apply Finset.card_image_of_injOn
  intro A hA B hB he
  change D∪A=D∪B at he
  have ha:=Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1
  have hb:=Finset.mem_powerset.mp (Finset.mem_filter.mp hB).1
  ext n
  constructor
  · intro hn
    have hnd: n∉D:=(Finset.mem_sdiff.mp (ha hn)).2
    have h:n∈D∪B:=by rw [←he];exact Finset.mem_union_right D hn
    exact (Finset.mem_union.mp h).resolve_left hnd
  · intro hn
    have hnd: n∉D:=(Finset.mem_sdiff.mp (hb hn)).2
    have h:n∈D∪A:=by rw [he];exact Finset.mem_union_right D hn
    exact (Finset.mem_union.mp h).resolve_left hnd

#print axioms forced_residual_fiber
#print axioms forced_residual_fiber_card
end
end Erdos287
