import SignedMaskCompression
open scoped BigOperators
section
variable {ι G : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup G]
def maskMass (w : ι→G) (x : ι→Bool) : G := ∑ i,if x i then w i else 0
def signedWeight (w : ι→G) (x : ι→Bool) (i : ι) : G := if x i then w i else -w i
def flipMask (x : ι→Bool) (S : Finset ι) (i : ι) : Bool := if i∈S then !x i else x i
theorem signed_flip_change (w : ι→G) (x : ι→Bool) (S : Finset ι) :
    maskMass w x-maskMass w (flipMask x S)=∑ i∈S,signedWeight w x i := by
  unfold maskMass
  rw [←Finset.sum_sub_distrib]
  have hs : S = Finset.univ.filter (fun i=>i∈S) := by ext i; simp
  conv_rhs => rw [hs,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i hi'
  by_cases hi : i∈S
  · cases hx : x i <;> simp [flipMask,hi,signedWeight,hx]
  · simp [flipMask,hi,signedWeight]
-- Actual primitive signed zero-sum lemma: no proper nonempty set of flips
-- preserves the modular row if only a complementary pair is allowed.
theorem primitive_signed_row (w : ι→G) (x : ι→Bool) (t : G)
    (h0 : maskMass w x=t)
    (h : ∀ y,maskMass w y=t → y=x ∨ y=fun i=> !x i)
    (S : Finset ι) (hne : S.Nonempty) (hproper : S≠Finset.univ) :
    ∑ i∈S,signedWeight w x i ≠ 0 := by
  intro hz
  have he := signed_flip_change w x S
  rw [hz,sub_eq_zero] at he
  have ht : maskMass w (flipMask x S)=t := he.symm.trans h0
  rcases h _ ht with hsame|hopp
  · obtain ⟨i,hi⟩ := hne
    have hh := congrFun hsame i
    simp only [flipMask,hi,ite_true] at hh
    cases hx:x i <;> simp [hx] at hh
  · have hh : ∀ i : ι,i∈S := by
      intro i
      by_contra hn
      have hi := congrFun hopp i
      simp only [flipMask,hn,ite_false] at hi
      cases hx:x i <;> simp [hx] at hi
    exact hproper (Finset.eq_univ_of_forall hh)
#print axioms primitive_signed_row
theorem full_signed_mass_zero (w : ι→G) (x : ι→Bool)
    (h : maskMass w x=maskMass w (fun i=> !x i)) :
    ∑ i,signedWeight w x i=0 := by
  have he := signed_flip_change w x Finset.univ
  have hf : flipMask x Finset.univ=(fun i=> !x i) := by funext i; simp [flipMask]
  rw [hf,h,sub_self] at he
  exact he.symm
#print axioms full_signed_mass_zero
end
