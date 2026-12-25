import GreedyIntegerThreshold
import PrimitiveZeroDecomposition
import ZeroFlipPacking
open scoped BigOperators
section
variable {I : Type*} [Fintype I] [DecidableEq I] {p : ℕ} [NeZero p]
/-- A row of injective signed residues has exponentially many solutions
once its size exceeds the integer block threshold. -/
theorem greedy_packed_rows (hp : p.Prime) (w : I→ZMod p) (x : I→Bool)
    (U : Finset I) (hi : Set.InjOn (signedWeight w x) (↑U : Set I))
    (hz : ∀ i∈U,signedWeight w x i≠0)
    (n t L r : ℕ) (hn : 0<n) (ht : 0<t)
    (hcap : p≤n*t) (hpow : p≤2^L) (hk : 2*n*L≤t)
    (hsize : r*(4*t)≤U.card) :
    2^r≤Fintype.card {y : I→Bool // maskMass w y=maskMass w x} := by
  classical
  apply packed_mask_lower_bound w x U (4*t) r (by omega) _ hsize
  intro A hAU hAc
  obtain ⟨B,hBA,hBc⟩ := Finset.exists_subset_card_eq (show 2*t≤A.card by omega)
  let C := A\B
  have hC : C.card=A.card-B.card := Finset.card_sdiff_of_subset hBA
  obtain ⟨D,hDC,hDc⟩ := Finset.exists_subset_card_eq (show 2*t≤C.card by omega)
  have hBD : Disjoint B D := Finset.disjoint_left.mpr
    (fun i hi hd=>(Finset.mem_sdiff.mp (hDC hd)).2 hi)
  have hBDA : B∪D⊆A := Finset.union_subset hBA (hDC.trans Finset.sdiff_subset)
  obtain ⟨E,hE,hEn,hmass⟩ := greedy_mask_flip hp w x B D hBD
    (fun i hi' j hj' he=>hi (hAU (hBDA hi')) (hAU (hBDA hj')) he)
    (fun i hi'=>hz i (hAU (hBDA hi'))) n t hn (by omega) (by omega)
    (by rw [hBc,show 2*t-t=t by omega]; omega) (by rw [hDc,show 2*t-t=t by omega]; omega)
    (greedy_integer_power p n t L hn hpow hk)
  have hZ := signed_flip_change w x E
  rw [hmass,sub_self] at hZ
  have hEcard : E.card≤4*t := by
    have hle := (Finset.card_le_card hE).trans (Finset.card_union_le B D)
    omega
  exact ⟨E,hE.trans hBDA,hEn,hZ.symm,hEcard⟩
#print axioms greedy_packed_rows
end

section
variable {I : Type*} [Fintype I] [DecidableEq I] {p : ℕ} [NeZero p]
/-- A row whose only solutions are complementary cannot contain two sufficiently
large disjoint blocks of distinct residues. -/
theorem complementary_row_bound (hp : p.Prime) (w : I→ZMod p) (x : I→Bool)
    (U : Finset I) (hi : Set.InjOn (signedWeight w x) (↑U : Set I))
    (hz : ∀ i∈U,signedWeight w x i≠0) (n t L : ℕ)
    (hn : 0<n) (ht : 0<t)
    (hcap : p≤n*t) (hpow : p≤2^L) (hk : 2*n*L≤t)
    (htwo : Fintype.card {y : I→Bool // maskMass w y=maskMass w x}≤2) :
    U.card<8*t := by
  by_contra h
  have hh := greedy_packed_rows hp w x U hi hz n t L 2 hn ht hcap hpow hk (by omega)
  norm_num at hh
  omega
#print axioms complementary_row_bound
end

section
variable {I : Type*} [Fintype I] [DecidableEq I] {p : ℕ} [NeZero p]
/-- Stronger primitive-block obstruction: a proper subset of a primitive
zero-sum block cannot satisfy the threshold for even one zero-sum flip. -/
theorem primitive_block_integer_bound (hp : p.Prime) (w : I→ZMod p)
    (U : Finset I) (b : I) (hb : b∈U) (hprim : primitiveZero w U)
    (hi : Set.InjOn w (↑U : Set I))
    (hz : ∀ i∈U,w i≠0)
    (n t L : ℕ) (hn : 0<n) (ht : 0<t)
    (hcap : p≤n*t) (hpow : p≤2^L) (hk : 2*n*L≤t) :
    U.card≤4*t := by
  by_contra h
  let V := U.erase b
  have hV : V.card=U.card-1 := Finset.card_erase_of_mem hb
  have hVU : V⊆U := Finset.erase_subset _ _
  obtain ⟨A,hA,hAc⟩ := Finset.exists_subset_card_eq (show 2*t≤V.card by omega)
  let Q := V\A
  have hQ : Q.card=V.card-A.card := Finset.card_sdiff_of_subset hA
  obtain ⟨B,hB,hBc⟩ := Finset.exists_subset_card_eq (show 2*t≤Q.card by omega)
  have hAB : A∪B⊆V := Finset.union_subset hA (hB.trans Finset.sdiff_subset)
  have hdis : Disjoint A B := Finset.disjoint_left.mpr
    (fun i hi hj=>(Finset.mem_sdiff.mp (hB hj)).2 hi)
  let x : I→Bool := fun _=>true
  have hw : signedWeight w x=w := by funext i; simp [signedWeight,x]
  obtain ⟨C,hC,hCn,hCm⟩ := greedy_mask_flip hp w x A B hdis
      (by rw [hw]; exact fun i hi' j hj' he=>hi (hVU (hAB hi')) (hVU (hAB hj')) he)
      (by rw [hw]; exact fun i hi'=>hz i (hVU (hAB hi')))
      n t hn (by omega) (by omega)
      (by rw [hAc,show 2*t-t=t by omega]; omega)
      (by rw [hBc,show 2*t-t=t by omega]; omega)
      (greedy_integer_power p n t L hn hpow hk)
  have hZ := signed_flip_change w x C
  rw [hCm,sub_self,hw] at hZ
  have hCV := hC.trans hAB
  have hproper : C⊂U := by
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨hCV.trans hVU,?_⟩
    intro he
    exact Finset.notMem_erase b U (hCV (he.symm ▸ hb))
  exact hprim.2.2 C hproper hCn hZ.symm
#print axioms primitive_block_integer_bound
end
