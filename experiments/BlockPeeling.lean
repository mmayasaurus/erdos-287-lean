import Mathlib.Tactic
open scoped BigOperators
/-! Exact staged block decoding. Each stage can use a new clearing
scale and a small (possibly wrapping) modulus. -/
def blockResidue {ι : Type*} [DecidableEq ι] (G : Finset ι) (w : ι→ℤ) (q : ℤ) (x : ι→Bool) : ℤ :=
    (∑ i∈G,if x i then w i else 0)%q
def blockDecodes {ι : Type*} [DecidableEq ι] (G : Finset ι) (w : ι→ℤ) (q : ℤ) : Prop :=
    ∀ x y : ι→Bool, blockResidue G w q x=blockResidue G w q y → ∀ i∈G,x i=y i
theorem block_peel {ι : Type*} [DecidableEq ι] (S G : Finset ι)
    (a : ι→ℚ) (w : ι→ℤ) (q : ℤ) (scale : ℚ) (x y : ι→Bool)
    (hG : G⊆S)
    (hscale : ∀ i∈S,(w i:ℚ)=scale*a i)
    (hout : ∀ i∈S\G,q∣w i)
    (hdecode : blockDecodes G w q)
    (he : (∑ i∈S,if x i then a i else 0)=∑ i∈S,if y i then a i else 0) :
    ∀ i∈G,x i=y i := by
  have hmap (b : ι→Bool) :
      ((∑ i∈S,if b i then w i else 0 : ℤ):ℚ)=scale*(∑ i∈S,if b i then a i else 0) := by
    push_cast
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases h : b i=true <;> simp [h,hscale i hi]
  have hsum : (∑ i∈S,if x i then w i else 0) = ∑ i∈S,if y i then w i else 0 := by
    exact_mod_cast (show ((∑ i∈S,if x i then w i else 0 : ℤ):ℚ)=
      ((∑ i∈S,if y i then w i else 0 : ℤ):ℚ) by rw [hmap,hmap,he])
  have hs (b : ι→Bool) :
      (∑ i∈G,if b i then w i else 0)+(∑ i∈S\G,if b i then w i else 0)=
      ∑ i∈S,if b i then w i else 0 := by
    rw [add_comm]
    exact Finset.sum_sdiff hG
  have hd (b : ι→Bool) : q∣∑ i∈S\G,if b i then w i else 0 := by
    apply Finset.dvd_sum
    intro i hi
    split_ifs <;> simp [hout i hi]
  rw [←hs x,←hs y] at hsum
  have hm := congrArg (fun z : ℤ=>z%q) hsum
  have hmod (b : ι→Bool) : ((∑ i∈G,if b i then w i else 0)+(∑ i∈S\G,if b i then w i else 0))%q=(∑ i∈G,if b i then w i else 0)%q := by
    rw [Int.add_emod,Int.emod_eq_zero_of_dvd (hd b),add_zero,Int.emod_emod]
  rw [hmod x,hmod y] at hm
  exact hdecode x y hm
inductive BlockCert {ι : Type*} [DecidableEq ι] (a : ι→ℚ) : Finset ι→Prop
  | empty : BlockCert a ∅
  | step (S G : Finset ι) (w : ι→ℤ) (q : ℤ) (scale : ℚ)
      (hG : G⊆S)
      (hscale : ∀ i∈S,(w i:ℚ)=scale*a i)
      (hout : ∀ i∈S\G,q∣w i)
      (hdecode : blockDecodes G w q)
      (next : BlockCert a (S\G)) : BlockCert a S
theorem block_cert_injective {ι : Type*} [DecidableEq ι] (a : ι→ℚ) (S : Finset ι)
    (h : BlockCert a S) (x y : ι→Bool)
    (he : (∑ i∈S,if x i then a i else 0)=∑ i∈S,if y i then a i else 0) :
    ∀ i∈S,x i=y i := by
  induction h with
  | empty => simp
  | step S G w q scale hG hscale hout hd next ih =>
    have hg := block_peel S G a w q scale x y hG hscale hout hd he
    have hsum : (∑ i∈G,if x i then a i else 0)=∑ i∈G,if y i then a i else 0 := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [hg i hi]
    have hx := Finset.sum_sdiff hG (f:=fun i=>if x i then a i else 0)
    have hy := Finset.sum_sdiff hG (f:=fun i=>if y i then a i else 0)
    have hr : (∑ i∈S\G,if x i then a i else 0)=∑ i∈S\G,if y i then a i else 0 := by linarith
    intro i hi
    by_cases h : i∈G
    · exact hg i h
    · exact ih hr i (Finset.mem_sdiff.mpr ⟨hi,h⟩)
#print axioms block_peel
#print axioms block_cert_injective
theorem block_decode_of_local {ι : Type*} [DecidableEq ι] {n : ℕ}
    (G : Finset ι) (idx : Fin n→ι) (w : ι→ℤ) (q : ℤ)
    (hcover : ∀ i∈G,∃ k,idx k=i)
    (hsum : ∀ x : ι→Bool, (∑ i∈G,if x i then w i else 0)=
      ∑ j : Fin n,if x (idx j) then w (idx j) else 0)
    (h : Function.Injective (fun x : Fin n→Bool => (∑ j,if x j then w (idx j) else 0)%q)) :
    blockDecodes G w q := by
  intro x y he i hi
  unfold blockResidue at he
  rw [hsum,hsum] at he
  have hh : (fun j=>x (idx j))=(fun j=>y (idx j)) := h he
  obtain ⟨k,rfl⟩ := hcover i hi
  exact congrFun hh k
#print axioms block_decode_of_local
