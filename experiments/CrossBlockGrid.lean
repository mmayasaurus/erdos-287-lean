import LocalSignedGrid
open Classical
open scoped BigOperators
namespace Erdos287

/-- If a disjoint family of local changes preserves the grid, any
maximal prime power absent from that grid must have at least two
different carrier blocks. Inside each width-two block phase
cancellation is impossible. -/
theorem cross_block_grid_compensation (I S:Finset ℕ) (B:ℕ→Finset ℕ)
    (a:ℕ→ℕ) (pos:ℕ→Bool) (p e K:ℕ)
    (hp:p.Prime) (he:0<e) (hK:¬p^e∣K)
    (hS:S=I.biUnion B)
    (_hdis:∀ i∈I,∀ j∈I,i≠j→Disjoint (B i) (B j))
    (hbox:∀ i∈I,∀ n∈B i,0<n∧a i≤n∧n≤a i+2)
    (hmax:∀ n∈S,¬p^(e+1)∣n)
    (hgrid:(signedGridMass S pos).den∣K)
    (i:ℕ) (hi:i∈I) (n:ℕ) (hn:n∈B i) (hd:p^e∣n):
    ∃ j∈I,j≠i∧∃ m∈B j,p^e∣m:=by
  by_contra! h
  have hnS:n∈S:=by rw [hS];exact Finset.mem_biUnion.mpr ⟨i,hi,hn⟩
  have hpos:∀ m∈S,0<m:=by
    intro m hm
    rw [hS] at hm
    obtain ⟨j,hj,hmj⟩:=Finset.mem_biUnion.mp hm
    exact (hbox j hj m hmj).1
  have hmaxi:∀ m∈B i,¬p^(e+1)∣m:=by
    intro m hm
    apply hmax m
    rw [hS]
    exact Finset.mem_biUnion.mpr ⟨i,hi,hm⟩
  have hunique:∀ m∈S,m≠n→¬p^e∣m:=by
    intro m hm hmn hmd
    rw [hS] at hm
    obtain ⟨j,hj,hmj⟩:=Finset.mem_biUnion.mp hm
    by_cases hij:j=i
    · subst j
      exact local_prime_power_unique (B i) (a i) p e n hp he hn (hbox i hi) hd hmaxi m hmj hmn hmd
    · exact h j hj hij m hmj hmd
  exact hK ((signed_unique_power_survives S pos n p e hp he hnS hpos hd hunique).trans hgrid)

/-- Grid membership of two endpoint selections forces their
signed symmetric difference to preserve the grid. -/
theorem signed_difference_grid (A B:Finset ℕ) (K:ℕ)
    (hA:(gridMass A).den∣K) (hB:(gridMass B).den∣K):
    (signedGridMass ((A\B)∪(B\A)) (fun n=>decide (n∈A))).den∣K:=by
  classical
  have hd:Disjoint (A\B) (B\A):=by
    apply Finset.disjoint_left.mpr
    intro n hn hm
    exact (Finset.mem_sdiff.mp hm).2 (Finset.mem_sdiff.mp hn).1
  have h1:∑ n∈A\B,(if decide (n∈A) then (1:ℚ)/n else -(1:ℚ)/n)=gridMass (A\B):=by
    unfold gridMass
    apply Finset.sum_congr rfl
    intro n hn
    simp [(Finset.mem_sdiff.mp hn).1]
  have h2:∑ n∈B\A,(if decide (n∈A) then (1:ℚ)/n else -(1:ℚ)/n)= -gridMass (B\A):=by
    unfold gridMass
    rw [←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro n hn
    simp [neg_div,one_div, (Finset.mem_sdiff.mp hn).2]
  have h3:gridMass (A\B)+gridMass (A∩B)=gridMass A:=by
    unfold gridMass
    rw [←Finset.sum_union (by
      apply Finset.disjoint_left.mpr
      intro n hn hm
      exact (Finset.mem_sdiff.mp hn).2 (Finset.mem_inter.mp hm).2)]
    congr 1
    ext n
    simp
  have h4:gridMass (B\A)+gridMass (A∩B)=gridMass B:=by
    unfold gridMass
    rw [←Finset.sum_union (by
      apply Finset.disjoint_left.mpr
      intro n hn hm
      exact (Finset.mem_sdiff.mp hn).2 (Finset.mem_inter.mp hm).1)]
    congr 1
    ext n
    simp
    by_cases hn:n∈A <;> simp [hn]
  have he:signedGridMass ((A\B)∪(B\A)) (fun n=>decide (n∈A))=gridMass A-gridMass B:=by
    unfold signedGridMass
    rw [Finset.sum_union hd,h1,h2]
    linarith
  rw [he]
  exact (Rat.sub_den_dvd_lcm _ _).trans (Nat.lcm_dvd hA hB)
#print axioms cross_block_grid_compensation
#print axioms signed_difference_grid
end Erdos287
