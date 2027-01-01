import XingModDPExactness
open scoped BigOperators
namespace Erdos287
open Classical
noncomputable section

/-- The isolated-row test needs only its smallest complete cofactor
cap H, not an enumeration of all larger caps K. -/
theorem xing_mod_cap_reduction (p H K:ℕ) (F V:Finset ℕ)
    (hp:p.Prime) (hHK:H≤K) (hK:K<p) (hFV:F⊆V)
    (hV:∀ j∈V,0<j∧j≤H):
    (p-(∑ j∈F,Nat.lcmUpto K/j)%p)%p∈xingTopModDP p (fun j=>Nat.lcmUpto K/j) ((V\F).sort (·≤·)) ↔
    (p-(∑ j∈F,Nat.lcmUpto H/j)%p)%p∈xingTopModDP p (fun j=>Nat.lcmUpto H/j) ((V\F).sort (·≤·)) := by
  have h1:=xing_mod_row_choice_iff p K F V hp.pos hFV
  have h2:=xing_mod_row_choice_iff p H F V hp.pos hFV
  dsimp at h1 h2
  rw [h1,h2]
  constructor
  · rintro ⟨S,hS,hFS,hpS⟩
    exact ⟨S,hS,hFS,(xing_top_grid_rescale p H K hp hHK hK S (fun j hj=>hV j (hS hj))).mp hpS⟩
  · rintro ⟨S,hS,hFS,hpS⟩
    exact ⟨S,hS,hFS,(xing_top_grid_rescale p H K hp hHK hK S (fun j hj=>hV j (hS hj))).mpr hpS⟩

#print axioms xing_mod_cap_reduction
end
end Erdos287
