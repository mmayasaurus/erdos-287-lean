import GreedyPackedRows
import ResidueMultiplicityPacking
open scoped BigOperators
section
variable {I G : Type*} [Fintype I] [DecidableEq I] [AddCommGroup G] [DecidableEq G]
/-- All masks in the packed cube preserve an additional predicate, provided
every flip supported on U preserves it. This can encode gap safety and
fixed choices; it does not assume automatic preservation. -/
theorem packed_safe_lower_bound (w : I→G) (x : I→Bool) (U : Finset I) (b r : ℕ)
    (safe : (I→Bool)→Prop) [DecidablePred safe]
    (hSafe : ∀ S⊆U,safe (flipMask x S))
    (hb : 0<b)
    (hzero : ∀ A⊆U,b≤A.card → ∃ C⊆A,C.Nonempty ∧ (∑ i∈C,signedWeight w x i)=0 ∧ C.card≤b)
    (hsize : r*b≤U.card) :
    2^r≤Fintype.card {y : I→Bool // maskMass w y=maskMass w x ∧ safe y} := by
  classical
  obtain ⟨B,hB,hBn,hBz,hBd⟩ := zero_pack (signedWeight w x) U b r hb hzero hsize
  let f : Finset (Fin r)→{y : I→Bool // maskMass w y=maskMass w x ∧ safe y} := fun S =>
    ⟨flipMask x (flipBlocks B S),by
      have hpair : (↑S : Set (Fin r)).PairwiseDisjoint B := by
        intro i hi j hj hne
        exact hBd i j hne
      have hh := signed_flip_change w x (flipBlocks B S)
      rw [flipBlocks,Finset.sum_biUnion hpair] at hh
      simp [hBz] at hh
      refine ⟨(sub_eq_zero.mp hh).symm,hSafe _ ?_⟩
      intro i hi
      obtain ⟨j,hj,hji⟩ := Finset.mem_biUnion.mp hi
      exact hB j hji⟩
  have hi : Function.Injective f := by
    intro S T h
    exact flipBlocks_injective B hBn hBd (flipMask_injective x (congrArg Subtype.val h))
  simpa using Fintype.card_le_of_injective f hi
#print axioms packed_safe_lower_bound
end

section
variable {I : Type*} [Fintype I] [DecidableEq I] {p : ℕ} [NeZero p]
/-- Exact lower bound for masks respecting any predicate stable under all
subsets of the available flips. Bounded multiplicity transfers to this case. -/
theorem greedy_safe_multiplicity (hp : p.Prime) (w : I→ZMod p) (x : I→Bool)
    (U : Finset I) (m n t L r : ℕ) (hm : 0<m)
    (hf : ∀ g,(U.filter fun i=>signedWeight w x i=g).card≤m)
    (hz : ∀ i∈U,signedWeight w x i≠0)
    (safe : (I→Bool)→Prop) [DecidablePred safe] (hSafe : ∀ S⊆U,safe (flipMask x S))
    (hn : 0<n) (ht : 0<t) (hcap : p≤n*t) (hpow : p≤2^L) (hk : 2*n*L≤t)
    (hsize : r*(m*(4*t))≤U.card) :
    2^r≤Fintype.card {y : I→Bool // maskMass w y=maskMass w x ∧ safe y} := by
  classical
  apply packed_safe_lower_bound w x U (m*(4*t)) r safe hSafe (Nat.mul_pos hm (by omega)) _ hsize
  intro A hAU hAc
  have hAf : ∀ g,(A.filter fun i=>signedWeight w x i=g).card≤m := by
    intro g
    exact (Finset.card_le_card (Finset.filter_subset_filter _ hAU)).trans (hf g)
  have hcard := bounded_fiber_card (signedWeight w x) A m hAf
  have hbig : 4*t≤(A.image (signedWeight w x)).card :=
    Nat.le_of_mul_le_mul_left (hAc.trans hcard) hm
  obtain ⟨V,hVA,hVi,hVc⟩ := injective_representatives (signedWeight w x) A
  obtain ⟨B,hBV,hBc⟩ := Finset.exists_subset_card_eq (show 2*t≤V.card by omega)
  let Q := V\B
  have hQ : Q.card=V.card-B.card := Finset.card_sdiff_of_subset hBV
  obtain ⟨D,hDQ,hDc⟩ := Finset.exists_subset_card_eq (show 2*t≤Q.card by omega)
  have hBD : Disjoint B D := Finset.disjoint_left.mpr
    (fun i hi hd=>(Finset.mem_sdiff.mp (hDQ hd)).2 hi)
  have hBDV : B∪D⊆V := Finset.union_subset hBV (hDQ.trans Finset.sdiff_subset)
  obtain ⟨E,hE,hEn,hMass⟩ := greedy_mask_flip hp w x B D hBD
    (fun i hi j hj he=>hVi (hBDV hi) (hBDV hj) he)
    (fun i hi=>hz i (hAU (hVA (hBDV hi)))) n t hn (by omega) (by omega)
    (by rw [hBc,show 2*t-t=t by omega]; omega)
    (by rw [hDc,show 2*t-t=t by omega]; omega)
    (greedy_integer_power p n t L hn hpow hk)
  have hZ := signed_flip_change w x E
  rw [hMass,sub_self] at hZ
  have hEc : E.card≤4*t := by
    have hle := (Finset.card_le_card hE).trans (Finset.card_union_le B D)
    omega
  refine ⟨E,hE.trans (hBDV.trans hVA),hEn,hZ.symm,hEc.trans ?_⟩
  simpa using Nat.mul_le_mul_right (4*t) (show 1≤m by omega)
#print axioms greedy_safe_multiplicity
end

section
variable {I : Type*} [Fintype I] [DecidableEq I] {p : ℕ} [NeZero p]
/-- Actual inverse-cofactor row with all chosen sites independently safe. -/
theorem inverse_cofactor_safe_packed (hp : p.Prime) (w c : I→ZMod p) (x : I→Bool)
    (U : Finset I) (hc : Set.InjOn c (↑U : Set I))
    (hw : ∀ i∈U,c i*w i=1)
    (safe : (I→Bool)→Prop) [DecidablePred safe] (hSafe : ∀ S⊆U,safe (flipMask x S))
    (n t L r : ℕ) (hn : 0<n) (ht : 0<t)
    (hcap : p≤n*t) (hpow : p≤2^L) (hk : 2*n*L≤t)
    (hsize : r*(2*(4*t))≤U.card) :
    2^r≤Fintype.card {y : I→Bool // maskMass w y=maskMass w x ∧ safe y} := by
  letI : Fact p.Prime := ⟨hp⟩
  apply greedy_safe_multiplicity hp w x U 2 n t L r (by omega) _ _ safe hSafe hn ht hcap hpow hk hsize
  · intro g
    apply signed_inverse_two_preimages (U.filter fun i=>signedWeight w x i=g) c x g
    · intro i hi j hj he
      exact hc (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hj).1 he
    · intro i hi
      obtain ⟨hi,hg⟩ := Finset.mem_filter.mp hi
      rw [←hg]
      cases hx:x i <;> simp [signedWeight,hx,hw i hi]
  · intro i hi hz
    have hne : w i≠0 := by intro h; have hh:=hw i hi; simp [h] at hh
    cases hx:x i <;> simp_all [signedWeight]
#print axioms inverse_cofactor_safe_packed
end
