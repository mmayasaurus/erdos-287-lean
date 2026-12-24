module
public import PacketFiveResidualExact
@[expose] public section
namespace Erdos287

/-- Any fully forced sorted list may be removed without losing
the information that the original remaining sum is exact. -/
theorem forced_subset_residual (xs F : List Nat)
    (ho : xs.Pairwise (· < ·)) (hF : F.Pairwise (· < ·))
    (hsub : ∀ d∈F,d∈xs) (hs : unitSum xs=1) :
    unitSum (xs.filter (fun d=>decide (d∉F)))=1-unitSum F := by
  let ys := xs.filter (fun d=>decide (d∈F))
  have hy : ys=F := by
    have h1 : ys.Sublist F := by
      apply sorted_subset_sublist
      · exact ho.filter _
      · exact hF
      · intro d hd
        exact of_decide_eq_true (List.mem_filter.mp hd).2
    have h2 : F.Sublist ys := by
      apply sorted_subset_sublist
      · exact hF
      · exact ho.filter _
      · intro d hd
        exact List.mem_filter.mpr ⟨hsub d hd,decide_eq_true hd⟩
    exact h1.antisymm h2
  have hsp := packet_filter_split xs (fun d=>decide (d∈F))
  change unitSum xs=unitSum ys+unitSum (xs.filter (fun d=> !decide (d∈F))) at hsp
  rw [hs,hy] at hsp
  have hh : (fun d : Nat=> !decide (d∈F))=(fun d=>decide (d∉F)) := by
    funext d
    by_cases h : d∈F <;> simp [h]
  rw [hh] at hsp
  linarith

#print axioms forced_subset_residual
end Erdos287
