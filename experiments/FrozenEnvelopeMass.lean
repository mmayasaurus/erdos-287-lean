import FrozenEnvelopePrefix
open scoped BigOperators
/-- Quantitative transfer from prefix-count bounds to the selected
reciprocal mass of two actual equal-cardinality finite masks.
This theorem deliberately exposes the combinatorial hypotheses. -/
theorem mask_prefix_mass_bound (A B : Finset ℕ) (a n d : ℕ)
    (ha : 0 < a)
    (hA : A⊆Finset.Ico a (a+n)) (hB : B⊆Finset.Ico a (a+n))
    (hcard : A.card=B.card)
    (hprefix : ∀ i < n,
      (B.filter (fun j=>j≤a+i)).card≤(A.filter (fun j=>j≤a+i)).card ∧
      (A.filter (fun j=>j≤a+i)).card≤(B.filter (fun j=>j≤a+i)).card+d) :
    0≤(∑ j∈A,(1:ℚ)/j)-(∑ j∈B,(1:ℚ)/j) ∧
      (∑ j∈A,(1:ℚ)/j)-(∑ j∈B,(1:ℚ)/j)≤(d:ℚ)/a := by
  classical
  let x : ℕ→ℚ := fun i=>if a+i∈A then 1 else 0
  let y : ℕ→ℚ := fun i=>if a+i∈B then 1 else 0
  let w : ℕ→ℚ := fun i=>(1:ℚ)/(a+i:ℕ)
  have hmap (S : Finset ℕ) (hS : S⊆Finset.Ico a (a+n)) (i : ℕ) (hi:i≤n) :
      ((Finset.range i).filter (fun j=>a+j∈S)).image (fun j=>a+j)=S.filter (fun j=>j < a+i) := by
    ext j
    constructor
    · intro hj
      obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hj
      obtain ⟨hk1,hk2⟩ := Finset.mem_filter.mp hk
      exact Finset.mem_filter.mpr ⟨hk2,by have := Finset.mem_range.mp hk1;omega⟩
    · intro hj
      obtain ⟨hjS,hjlt⟩ := Finset.mem_filter.mp hj
      have hjb := Finset.mem_Ico.mp (hS hjS)
      exact Finset.mem_image.mpr ⟨j-a,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),by simpa [show a+(j-a)=j by omega] using hjS⟩,by omega⟩
  have hinj : Function.Injective (fun i:ℕ=>a+i) := fun i j h=>by change a+i=a+j at h; omega
  have hcount (S : Finset ℕ) (hS : S⊆Finset.Ico a (a+n)) (i : ℕ) (hi:i≤n) :
      (∑ j∈Finset.range i,(if a+j∈S then (1:ℚ) else 0))=((S.filter (fun j=>j < a+i)).card:ℚ) := by
    rw [←Finset.sum_filter]
    simp only [Finset.sum_const,nsmul_eq_mul,mul_one]
    rw [←Finset.card_image_of_injective _ hinj,hmap S hS i hi]
  have hsA : A.filter (fun j=>j < a+n)=A := Finset.filter_true_of_mem (fun j hj=>(Finset.mem_Ico.mp (hA hj)).2)
  have hsB : B.filter (fun j=>j < a+n)=B := Finset.filter_true_of_mem (fun j hj=>(Finset.mem_Ico.mp (hB hj)).2)
  have hxy : ∑ i∈Finset.range n,x i=∑ i∈Finset.range n,y i := by
    unfold x y
    rw [hcount A hA n le_rfl,hcount B hB n le_rfl,hsA,hsB,hcard]
  have hp : ∀ i < n,0≤∑ j∈Finset.range (i+1),(x j-y j) ∧ (∑ j∈Finset.range (i+1),(x j-y j))≤d := by
    intro i hi
    rw [Finset.sum_sub_distrib]
    unfold x y
    rw [hcount A hA (i+1) (by omega),hcount B hB (i+1) (by omega)]
    have h1 : A.filter (fun j=>j < a+(i+1))=A.filter (fun j=>j≤a+i) := by ext j; simp only [Finset.mem_filter]; constructor <;> intro hh <;> exact ⟨hh.1,by omega⟩
    have h2 : B.filter (fun j=>j < a+(i+1))=B.filter (fun j=>j≤a+i) := by ext j; simp only [Finset.mem_filter]; constructor <;> intro hh <;> exact ⟨hh.1,by omega⟩
    rw [h1,h2]
    obtain ⟨hl,hh⟩ := hprefix i hi
    constructor
    · exact sub_nonneg.mpr (by exact_mod_cast hl)
    · have hh' : ((A.filter (fun j=>j≤a+i)).card:ℚ)≤(B.filter (fun j=>j≤a+i)).card+d := by exact_mod_cast hh
      linarith
  have hw : ∀ i < n,w (i+1)≤w i := by
    intro i hi
    unfold w
    apply one_div_le_one_div_of_le
    · exact_mod_cast (show 0 < a+i by omega)
    · exact_mod_cast (show a+i≤a+(i+1) by omega)
  have h := prefix_weight_bound x y w n d (by positivity) hw hxy hp
  have hmass (S : Finset ℕ) (hS : S⊆Finset.Ico a (a+n)) :
      (∑ i∈Finset.range n,(if a+i∈S then (1:ℚ) else 0)*w i)=∑ j∈S,(1:ℚ)/j := by
    simp only [ite_mul,one_mul,zero_mul]
    rw [←Finset.sum_filter]
    unfold w
    have he : (∑ j∈((Finset.range n).filter (fun i=>a+i∈S)).image (fun i=>a+i),(1:ℚ)/j)=∑ i∈(Finset.range n).filter (fun i=>a+i∈S),(1:ℚ)/(a+i:ℕ) := Finset.sum_image (fun _ _ _ _ he=>hinj he)
    rw [←he,hmap S hS n le_rfl]
    rw [Finset.filter_true_of_mem (fun j hj=>(Finset.mem_Ico.mp (hS hj)).2)]
  unfold x y at h
  rw [hmass A hA,hmass B hB] at h
  have hw0 : w 0=1/(a:ℚ) := by simp [w]
  have hwpos : 0≤w n := by dsimp [w];positivity
  rw [hw0] at h
  constructor
  · exact h.1
  · have hh := mul_nonneg (show 0≤(d:ℚ) by positivity) hwpos
    have hle := h.2
    rw [mul_sub,show (d:ℚ)*(1/a)=(d:ℚ)/a by ring] at hle
    linarith
#print axioms mask_prefix_mass_bound
