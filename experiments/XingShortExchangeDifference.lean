import XingShortExchangeRigidity
open scoped BigOperators
namespace Erdos287
open Classical
noncomputable section

/-- The frozen-site condition applies to a difference of two
subsets, not only a preselected signed modification. -/
theorem xing_signed_symmdiff_mass (A B:Finset ℕ):
    xingSignedGridMass ((A\B)∪(B\A)) (fun n=>decide (n∈A))=
      (∑ n∈A,(1:ℚ)/n)-(∑ n∈B,(1:ℚ)/n) := by
  have hd:Disjoint (A\B) (B\A):=Finset.disjoint_left.mpr (fun n hn hb=>(Finset.mem_sdiff.mp hn).2 (Finset.mem_sdiff.mp hb).1)
  have h1:∑ n∈A\B,(if decide (n∈A) then (1:ℚ)/n else -(1:ℚ)/n)=∑ n∈A\B,(1:ℚ)/n:=by
    apply Finset.sum_congr rfl
    intro n hn
    simp [(Finset.mem_sdiff.mp hn).1]
  have h2:∑ n∈B\A,(if decide (n∈A) then (1:ℚ)/n else -(1:ℚ)/n)= -(∑ n∈B\A,(1:ℚ)/n):=by
    rw [←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro n hn
    simp [(Finset.mem_sdiff.mp hn).2,neg_div]
  unfold xingSignedGridMass
  rw [Finset.sum_union hd,h1,h2]
  have ha:=Finset.sum_sdiff (f:=fun n:ℕ=>(1:ℚ)/n) (show A∩B⊆A from Finset.inter_subset_left)
  have hb:=Finset.sum_sdiff (f:=fun n:ℕ=>(1:ℚ)/n) (show A∩B⊆B from Finset.inter_subset_right)
  have hA:A\(A∩B)=A\B:=by ext n;simp
  have hB:B\(A∩B)=B\A:=by ext n;simp
  rw [hA] at ha
  rw [hB] at hb
  linarith

theorem xing_short_grid_exchange_agreement (A B U F:Finset ℕ) (a L K Y:ℕ)
    (hA:A⊆U) (hB:B⊆U) (hU:∀ n∈U,0<n∧a≤n∧n≤a+L)
    (hF:F⊆U) (hKY:∀ p:ℕ,p.Prime→Y<p→¬p∣K)
    (hFactor:∀ n∈F,∃ p:ℕ,p.Prime∧L<p∧Y<p∧p∣n)
    (hgrid:((∑ n∈A,(1:ℚ)/n)-(∑ n∈B,(1:ℚ)/n)).den∣K):
    ∀ n∈F,n∈A↔n∈B := by
  let S:=(A\B)∪(B\A)
  have hS:S⊆U:=Finset.union_subset (Finset.sdiff_subset.trans hA) (Finset.sdiff_subset.trans hB)
  have hh:(xingSignedGridMass S (fun n=>decide (n∈A))).den∣K:=by
    rw [xing_signed_symmdiff_mass]
    exact hgrid
  intro n hn
  obtain ⟨p,hp,hL,hY,hd⟩:=hFactor n hn
  have hnot:=xing_short_exchange_no_large_power S a L K p 1 n hp (by decide)
    (by simpa using hL) (by simpa using hKY p hp hY)
    (fun m hm=>hU m (hS hm)) (by simpa using hd) (fun n=>decide (n∈A)) hh
  constructor
  · intro hna
    by_contra hnb
    exact hnot (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hna,hnb⟩))
  · intro hnb
    by_contra hna
    exact hnot (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hnb,hna⟩))

#print axioms xing_signed_symmdiff_mass
#print axioms xing_short_grid_exchange_agreement
end
end Erdos287
