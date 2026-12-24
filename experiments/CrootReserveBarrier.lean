module
public import PacketResidualGeneral
public import PacketCardThresholdMass
@[expose] public section
namespace Erdos287
/-- A residual completion reservoir has a precise separation cost.
If the prefix ends at M and the tail begins at N>M+2, joining
the two creates a large gap regardless of the rational sums. -/
theorem separated_reservoir_gap (xs ys : List Nat) (M N : Nat)
    (hpre : ∃ pre,xs=pre++[M]) (htail : ∃ post,ys=N::post)
    (hsep : M+3≤N) :
    ∃ pre post, xs++ys=pre++M::N::post ∧ M+3≤N := by
  obtain ⟨pre,rfl⟩ := hpre
  obtain ⟨post,rfl⟩ := htail
  exact ⟨pre,post,by simp [List.append_assoc],hsep⟩

/-- If completion is constrained to a tail with forbidden sites,
its available reciprocal mass is a necessary upper bound.
This is a general residual-mass condition and does not assume a
short-interval existence theorem also respects the gap condition. -/
theorem constrained_residual_capacity (xs F ys U : List Nat)
    (ho : xs.Pairwise (· < ·)) (hF : F.Pairwise (· < ·))
    (hsub : ∀ d∈F,d∈xs) (hs : unitSum xs=1)
    (he : ys=xs.filter (fun d=>decide (d∉F)))
    (hU : ∀ d∈ys,d∈U) :
    1-unitSum F≤unitSum U := by
  have h := forced_subset_residual xs F ho hF hsub hs
  have hn : ys.Nodup := by rw [he]; exact (ho.filter _).nodup
  have hh := rat_weighted_domination (fun d=>(1:Rat)/d) ys U hn hU
    (fun d=>div_nonneg (by decide) (Nat.cast_nonneg d))
  change unitSum ys≤unitSum U at hh
  rw [he,h] at hh
  exact hh

#print axioms separated_reservoir_gap
#print axioms constrained_residual_capacity
end Erdos287

namespace Erdos287
theorem existing_gap_survives_append (xs ys : List Nat) (a b : Nat)
    (h : ∃ pre post,xs=pre++a::b::post ∧ a+3≤b) :
    ∃ pre post,xs++ys=pre++a::b::post ∧ a+3≤b := by
  obtain ⟨pre,post,rfl,hgap⟩ := h
  exact ⟨pre,post++ys,by simp [List.append_assoc],hgap⟩
#print axioms existing_gap_survives_append
end Erdos287
