import XingEqualRowBidirectional
open scoped BigOperators
namespace Erdos287
open Classical
noncomputable section
/-- A one-sided smooth-grid correction cannot touch a missing
logarithmic-height row. The conclusion is on actual divisibility,
not a preselected set of frozen sites. -/
theorem xing_monotone_grid_frozen (A B U:Finset ℕ) (M K p e H:ℕ)
    (hp:p.Prime) (he:0<e) (hA:A⊆U) (hB:B⊆U)
    (hU:∀ n∈U,0<n∧n≤M)
    (hK:¬p^e∣K) (hH:M/p^e≤H) (hH0:0<H) (hsize:7*(H:ℝ)<Real.log (p:ℝ))
    (hgrid:((∑ n∈A,(1:ℚ)/n)-(∑ n∈B,(1:ℚ)/n)).den∣K)
    (hmono:A⊆B∨B⊆A):
    ∀ n∈U,p^e∣n→(n∈A↔n∈B) := by
  intro n hn hd
  by_contra hne
  have hmass:=xing_equal_mass_log_row A B U M K p e H hp he hA hB hU hK hH hH0 hsize hgrid
  have hpos:∀ n∈A∪B,0<n:=fun n hn=>(hU n (Finset.union_subset hA hB hn)).1
  have hchange:∃ n∈U.filter (fun m=>p^e∣m),¬(n∈A↔n∈B):=⟨n,Finset.mem_filter.mpr ⟨hn,hd⟩,hne⟩
  obtain ⟨⟨x,hx,hxa,hxb⟩,⟨y,hy,hyb,hya⟩⟩:=
    xing_equal_row_bidirectional A B (U.filter (fun m=>p^e∣m)) hpos hmass hchange
  rcases hmono with he|he
  · exact hxb (he hxa)
  · exact hya (he hyb)
#print axioms xing_monotone_grid_frozen
end
end Erdos287
