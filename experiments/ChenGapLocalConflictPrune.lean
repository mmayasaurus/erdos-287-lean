import ChenLocalGapFiberFactor
open scoped BigOperators
namespace Erdos287
open Classical
noncomputable section
/-- An internal adjacent pair can be tested wholly inside its
row. These locally constrained fibers therefore yield a sharper
bound than unfiltered arithmetic multiplicities. -/
def rowGapSafe (R S:Finset ℕ) : Prop :=
    ∀ n∈R,n+1∈R→n∈S∨n+1∈S

instance (R S:Finset ℕ): Decidable (rowGapSafe R S):=by
  unfold rowGapSafe
  infer_instance

theorem gap_safe_row_projection (U S:Finset ℕ) (a M:ℕ)
    (hU:U⊆Finset.Icc a M) (hg:gapSafe S a M):
    rowGapSafe U (S∩U) := by
  intro n hn hn'
  have h1:=Finset.mem_Icc.mp (hU hn)
  have h2:=Finset.mem_Icc.mp (hU hn')
  rcases hg.2.2 n h1.1 (by omega) with h|h
  · exact Or.inl (Finset.mem_inter.mpr ⟨h,hn⟩)
  · exact Or.inr (Finset.mem_inter.mpr ⟨h,hn'⟩)

theorem gap_safe_fiber_local_upper (U V:Finset ℕ) (w:ℕ→ℚ) (x y:ℚ) (a M:ℕ)
    (hd:Disjoint U V) (hU:U⊆Finset.Icc a M) (hV:V⊆Finset.Icc a M)
    (hr:∀ A⊆U,∀ B⊆U,∀ C⊆V,∀ D⊆V,
      (∑ n∈A,w n)+(∑ n∈C,w n)=(∑ n∈B,w n)+(∑ n∈D,w n) →
        (∑ n∈A,w n)=(∑ n∈B,w n))
    (hx:(reciprocalMassFiber U w x).Nonempty) (hy:(reciprocalMassFiber V w y).Nonempty):
    ((reciprocalMassFiber (U∪V) w (x+y)).filter (fun S=>gapSafe S a M)).card≤
      ((reciprocalMassFiber U w x).filter (rowGapSafe U)).card*
      ((reciprocalMassFiber V w y).filter (rowGapSafe V)).card := by
  rw [←reciprocal_mass_local_filter_factor U V w x y hd hr hx hy (rowGapSafe U) (rowGapSafe V)]
  apply Finset.card_le_card
  intro S hS
  obtain ⟨h1,h2⟩:=Finset.mem_filter.mp hS
  exact Finset.mem_filter.mpr ⟨h1,gap_safe_row_projection U S a M hU h2,gap_safe_row_projection V S a M hV h2⟩
#print axioms gap_safe_row_projection
#print axioms gap_safe_fiber_local_upper
end
end Erdos287
