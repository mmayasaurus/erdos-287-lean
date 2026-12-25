import Mathlib.Tactic
open scoped BigOperators
/-! An exact signed relation can be peeled whenever a row has a
single nonzero cleared coefficient modulo a prime. The proof does
not require every term to have such a witness initially. -/
def PeelingRule {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (w : ι→ℤ) (p : ℤ) (i : ι) : Prop :=
    i∈S ∧ 1<p ∧ ¬p∣w i ∧ ∀ j∈S.erase i,p∣w j
theorem peel_single_coefficient {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (w z : ι→ℤ) (p : ℤ) (i : ι)
    (h : PeelingRule S w p i) (hz : ∀ j∈S,-1≤z j ∧ z j≤1)
    (he : ∑ j∈S, z j*w j=0) : z i=0 := by
  obtain ⟨hi,hp,hni,hdiv⟩ := h
  have hd : p∣∑ j∈S.erase i,z j*w j := by
    apply Finset.dvd_sum
    intro j hj
    exact dvd_mul_of_dvd_right (hdiv j hj) _
  have hs := Finset.sum_erase_add S (fun j => z j*w j) hi
  rw [he] at hs
  have hm : p∣z i*w i := by
    have hneg : z i*w i=-(∑ j∈S.erase i,z j*w j) := by linarith
    rw [hneg]
    exact dvd_neg.mpr hd
  obtain ⟨hl,hu⟩ := hz i hi
  interval_cases hzi : z i
  · exfalso
    rw [neg_one_mul] at hm
    exact hni (dvd_neg.mp hm)
  · rfl
  · exfalso
    rw [one_mul] at hm
    exact hni hm
#print axioms peel_single_coefficient
/-- General peeling certificate: each stage may choose its own
integer representation of the same rational weights. -/
def PeelChain {ι : Type*} [DecidableEq ι] (a : ι→ℚ) : Finset ι→Prop
  | S => ∃ L : List ι,
      L.toFinset=S ∧ L.Nodup ∧ ∀ k : Fin L.length,
        ∃ scale : ℚ, ∃ w : ι→ℤ, ∃ p : ℤ,
          scale≠0 ∧ (∀ j∈(L.drop k.val).toFinset, (w j:ℚ)=scale*a j) ∧
          PeelingRule (L.drop k.val).toFinset w p L[k.val]

theorem one_scaled_peel {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (a : ι→ℚ) (z w : ι→ℤ) (p : ℤ) (i : ι) (scale : ℚ)
    (h : PeelingRule S w p i)
    (hw : ∀ j∈S,(w j:ℚ)=scale*a j)
    (hz : ∀ j∈S,-1≤z j ∧ z j≤1)
    (he : ∑ j∈S,(z j:ℚ)*a j=0) : z i=0 := by
  apply peel_single_coefficient S w z p i h hz
  have hsum : (∑ j∈S,z j*w j:ℤ) = 0 := by
    have hQ : ((∑ j∈S,z j*w j:ℤ):ℚ)=0 := by
      push_cast
      have hrewrite : (∑ j∈S,(z j:ℚ)*(w j:ℚ))=scale*(∑ j∈S,(z j:ℚ)*a j) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        rw [hw j hj]
        ring
      rw [hrewrite,he,mul_zero]
    exact_mod_cast hQ
  exact hsum
#print axioms one_scaled_peel
/-- Recursive certificate, allowing a fresh cleared denominator at
each stage; every signed exact relation is zero on all indices. -/
inductive PeelCert {ι : Type*} [DecidableEq ι] (a : ι→ℚ) : Finset ι → Prop
  | empty : PeelCert a ∅
  | step (S : Finset ι) (i : ι) (w : ι→ℤ) (p : ℤ) (scale : ℚ)
      (hr : PeelingRule S w p i)
      (hw : ∀ j∈S,(w j:ℚ)=scale*a j)
      (next : PeelCert a (S.erase i)) : PeelCert a S
theorem peeling_rigid {ι : Type*} [DecidableEq ι] (a : ι→ℚ) (S : Finset ι)
    (h : PeelCert a S) (z : ι→ℤ)
    (hz : ∀ j∈S,-1≤z j ∧ z j≤1)
    (he : ∑ j∈S,(z j:ℚ)*a j=0) :
    ∀ j∈S,z j=0 := by
  induction h with
  | empty => simp
  | step S i w p scale hr hw next ih =>
    have hi : i∈S := hr.1
    have hzi := one_scaled_peel S a z w p i scale hr hw hz he
    have hrest : ∑ j∈S.erase i,(z j:ℚ)*a j=0 := by
      have hs := Finset.sum_erase_add S (fun j => (z j:ℚ)*a j) hi
      rw [he,hzi,Int.cast_zero,zero_mul,add_zero] at hs
      exact hs
    intro j hj
    by_cases hji : j=i
    · simpa [hji] using hzi
    · exact ih (fun j hj => hz j (Finset.mem_of_mem_erase hj)) hrest j (Finset.mem_erase.mpr ⟨hji,hj⟩)
#print axioms peeling_rigid
theorem staged_peeling_fixture :
    PeelCert (fun i : Fin 3 => (![1/2,1/3,1/4] : Fin 3→ℚ) i) Finset.univ := by
  apply PeelCert.step Finset.univ (2:Fin 3) (![6,4,3] : Fin 3→ℤ) 2 12
  · first | (unfold PeelingRule; decide +kernel) | decide +kernel
  · first | (unfold PeelingRule; decide +kernel) | decide +kernel
  apply PeelCert.step (Finset.univ.erase (2:Fin 3)) (0:Fin 3) (![3,2,0] : Fin 3→ℤ) 2 6
  · first | (unfold PeelingRule; decide +kernel) | decide +kernel
  · first | (unfold PeelingRule; decide +kernel) | decide +kernel
  apply PeelCert.step ((Finset.univ.erase (2:Fin 3)).erase (0:Fin 3)) (1:Fin 3) (![0,1,0] : Fin 3→ℤ) 2 3
  · first | (unfold PeelingRule; decide +kernel) | decide +kernel
  · first | (unfold PeelingRule; decide +kernel) | decide +kernel
  have he : (((Finset.univ : Finset (Fin 3)).erase 2).erase 0).erase 1=∅ := by decide +kernel
  rw [he]
  exact PeelCert.empty
#print axioms staged_peeling_fixture
theorem peeling_subset_injective {ι : Type*} [DecidableEq ι] (a : ι→ℚ)
    (S : Finset ι) (h : PeelCert a S) (x y : ι→Bool)
    (hs : (∑ j∈S,if x j then a j else 0) = ∑ j∈S,if y j then a j else 0) :
    ∀ j∈S,x j=y j := by
  let z : ι→ℤ := fun j => (if x j then 1 else 0)-(if y j then 1 else 0)
  have hz : ∀ j∈S,-1≤z j ∧ z j≤1 := by
    intro j hj
    simp only [z]
    split_ifs <;> norm_num
  have he : ∑ j∈S,(z j:ℚ)*a j=0 := by
    have hsum : (∑ j∈S,(z j:ℚ)*a j) =
        (∑ j∈S,if x j then a j else 0)-(∑ j∈S,if y j then a j else 0) := by
      rw [←Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      simp only [z,Int.cast_sub,Int.cast_ite,Int.cast_one,Int.cast_zero]
      split_ifs <;> ring
    rw [hsum,hs,sub_self]
  have hr := peeling_rigid a S h z hz he
  intro j hj
  have hh := hr j hj
  simp only [z] at hh
  cases hx : x j <;> cases hy : y j <;> simp_all
#print axioms peeling_subset_injective
theorem bounded_cleared_relation_zero {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (w z : ι→ℤ) (p : ℤ)
    (hp : 0<p) (hw : ∀ j∈S,0≤w j)
    (hz : ∀ j∈S,-1≤z j ∧ z j≤1)
    (hsmall : ∑ j∈S,w j<p)
    (hmod : p∣∑ j∈S,z j*w j) :
    ∑ j∈S,z j*w j=0 := by
  have hlo : -(∑ j∈S,w j)≤∑ j∈S,z j*w j := by
    rw [←Finset.sum_neg_distrib]
    apply Finset.sum_le_sum
    intro j hj
    have hh := mul_le_mul_of_nonneg_right (hz j hj).1 (hw j hj)
    simpa using hh
  have hhi : ∑ j∈S,z j*w j≤∑ j∈S,w j := by
    apply Finset.sum_le_sum
    intro j hj
    have hh := mul_le_mul_of_nonneg_right (hz j hj).2 (hw j hj)
    simpa using hh
  obtain ⟨k,hk⟩ := hmod
  have hk0 : k=0 := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with hlt|hgt
    · have hh := mul_le_mul_of_nonneg_left (show k≤-1 by omega) hp.le
      nlinarith
    · have hh := mul_le_mul_of_nonneg_left (show 1≤k by omega) hp.le
      nlinarith
  simp [hk0] at hk
  exact hk
#print axioms bounded_cleared_relation_zero
/-- Exact modular injectivity via a recursively changing clearing
scale and a single sufficiently large modulus. -/
theorem modular_peeling_rigid {ι : Type*} [DecidableEq ι]
    (a : ι→ℚ) (S : Finset ι) (h : PeelCert a S) (w z : ι→ℤ) (p : ℤ) (scale : ℚ)
    (hs : scale≠0) (hp : 0<p) (hw : ∀ j∈S,0≤w j)
    (hscale : ∀ j∈S,(w j:ℚ)=scale*a j)
    (hz : ∀ j∈S,-1≤z j ∧ z j≤1)
    (hsmall : ∑ j∈S,w j<p)
    (hmod : p∣∑ j∈S,z j*w j) : ∀ j∈S,z j=0 := by
  have hclear := bounded_cleared_relation_zero S w z p hp hw hz hsmall hmod
  have hQ : ((∑ j∈S,z j*w j:ℤ):ℚ)=0 := by exact_mod_cast hclear
  push_cast at hQ
  have hh : (∑ j∈S,(z j:ℚ)*(w j:ℚ))=scale*(∑ j∈S,(z j:ℚ)*a j) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [hscale j hj]
    ring
  rw [hh] at hQ
  exact peeling_rigid a S h z hz ((mul_eq_zero.mp hQ).resolve_left hs)
#print axioms modular_peeling_rigid
