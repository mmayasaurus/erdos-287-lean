import GreedyPackedRows
import SignedResidueMultiplicity
open scoped BigOperators
section
variable {I G : Type*} [Fintype I] [DecidableEq I] [AddCommGroup G] [DecidableEq G]
theorem bounded_fiber_card (w : I→G) (A : Finset I) (m : ℕ)
    (hm : ∀ g,(A.filter fun i=>w i=g).card≤m) :
    A.card≤m*(A.image w).card := by
  rw [Finset.card_eq_sum_card_image w A]
  calc
    _ ≤ ∑ _∈A.image w,m := Finset.sum_le_sum fun g _=>hm g
    _ = _ := by simp [mul_comm]
#print axioms bounded_fiber_card
/-- A representative subset retains all residue values and is injective. -/
theorem injective_representatives (w : I→G) (A : Finset I) :
    ∃ B⊆A,Set.InjOn w (↑B : Set I) ∧ B.card=(A.image w).card := by
  classical
  have hex : ∀ g : (A.image w : Set G),∃ i∈A,w i=g.val :=
    fun g=>Finset.mem_image.mp g.property
  choose f hf hfw using hex
  let B := Finset.univ.image f
  have hi : Function.Injective f := by
    intro a b h
    apply Subtype.ext
    rw [←hfw a,←hfw b,h]
  refine ⟨B,?_,?_,?_⟩
  · intro i hi
    obtain ⟨g,_,rfl⟩ := Finset.mem_image.mp hi
    exact hf g
  · intro i hi j hj he
    obtain ⟨g,_,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨h,_,rfl⟩ := Finset.mem_image.mp hj
    rw [hfw,hfw] at he
    exact congrArg f (Subtype.ext he)
  · change (Finset.univ.image f).card=_
    rw [Finset.card_image_of_injective _ hi,Finset.card_univ]
    exact Fintype.card_coe _
#print axioms injective_representatives
end

section
variable {I : Type*} [Fintype I] [DecidableEq I] {p : ℕ} [NeZero p]
/-- Bounded multiplicities only cost a factor m in the block-size threshold. -/
theorem greedy_packed_multiplicity (hp : p.Prime) (w : I→ZMod p) (x : I→Bool)
    (U : Finset I) (m n t L r : ℕ) (hm : 0<m)
    (hf : ∀ g,(U.filter fun i=>signedWeight w x i=g).card≤m)
    (hz : ∀ i∈U,signedWeight w x i≠0)
    (hn : 0<n) (ht : 0<t)
    (hcap : p≤n*t) (hpow : p≤2^L) (hk : 2*n*L≤t)
    (hsize : r*(m*(4*t))≤U.card) :
    2^r≤Fintype.card {y : I→Bool // maskMass w y=maskMass w x} := by
  classical
  apply packed_mask_lower_bound w x U (m*(4*t)) r (Nat.mul_pos hm (by omega)) _ hsize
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
#print axioms greedy_packed_multiplicity
end

section
variable {I : Type*} [Fintype I] [DecidableEq I] {p : ℕ} [NeZero p]
/-- Application to signed inverse cofactors: m=2, independent of row size.
The cofactor map must be injective in the field and all inverse identities hold. -/
theorem inverse_cofactor_packed (hp : p.Prime) (w c : I→ZMod p) (x : I→Bool)
    (U : Finset I)
    (hc : Set.InjOn c (↑U : Set I))
    (hw : ∀ i∈U,c i*w i=1)
    (n t L r : ℕ) (hn : 0<n) (ht : 0<t)
    (hcap : p≤n*t) (hpow : p≤2^L) (hk : 2*n*L≤t)
    (hsize : r*(2*(4*t))≤U.card) :
    2^r≤Fintype.card {y : I→Bool // maskMass w y=maskMass w x} := by
  letI : Fact p.Prime := ⟨hp⟩
  apply greedy_packed_multiplicity hp w x U 2 n t L r (by omega) _ _ hn ht hcap hpow hk hsize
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
#print axioms inverse_cofactor_packed
end
