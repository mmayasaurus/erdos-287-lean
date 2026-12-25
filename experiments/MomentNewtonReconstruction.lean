import Mathlib.Tactic
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.RingTheory.Polynomial.Vieta
open scoped BigOperators
open Finset
namespace MomentNewtonReconstruction
noncomputable section
variable {ι : Type*} [Fintype ι]

def e (x : ι→ℤ) (j : ℕ) : ℤ :=
    MvPolynomial.aeval x (MvPolynomial.esymm ι ℤ j)

def p (x : ι→ℤ) (j : ℕ) : ℤ := ∑ i, (x i)^j

theorem newton_eval (x : ι→ℤ) (k : ℕ) :
    (k:ℤ)*e x k = (-1)^(k+1)*∑ a ∈ Finset.antidiagonal k with a.1<k,
        (-1:ℤ)^a.1*e x a.1*p x a.2 := by
  have h := congrArg (MvPolynomial.aeval x) (MvPolynomial.mul_esymm_eq_sum ι ℤ k)
  simpa only [e,p, MvPolynomial.psum, map_mul,map_sum,map_pow,map_natCast,
    map_neg,map_one,MvPolynomial.aeval_X] using h

theorem esymm_eq_of_moments (x y : ι→ℤ) (n : ℕ)
    (h : ∀ j≤n, p x j=p y j) : ∀ j≤n,e x j=e y j := by
  intro j hj
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    by_cases hz : j=0
    · subst j; simp [e]
    · have hx:=newton_eval x j
      have hy:=newton_eval y j
      have he : (∑ a ∈ Finset.antidiagonal j with a.1<j, (-1:ℤ)^a.1*e x a.1*p x a.2)=
        ∑ a ∈ Finset.antidiagonal j with a.1<j, (-1:ℤ)^a.1*e y a.1*p y a.2 := by
        apply Finset.sum_congr rfl
        intro a ha
        have ha1 := (Finset.mem_filter.mp ha).2
        have ha2 := Finset.mem_antidiagonal.mp (Finset.mem_filter.mp ha).1
        rw [ih a.1 ha1 (by omega),h a.2 (by omega)]
      rw [he,←hy] at hx
      exact mul_left_cancel₀ (by exact_mod_cast hz) hx

theorem moment_polynomial_eq (x y : ι→ℤ)
    (h : ∀ j≤Fintype.card ι,p x j=p y j) :
    ((Finset.univ.val.map x).map fun t=>Polynomial.X-Polynomial.C t).prod =
    ((Finset.univ.val.map y).map fun t=>Polynomial.X-Polynomial.C t).prod := by
  rw [Multiset.prod_X_sub_X_eq_sum_esymm,Multiset.prod_X_sub_X_eq_sum_esymm]
  simp only [Multiset.card_map,Finset.card_val,Finset.card_univ]
  apply Finset.sum_congr rfl
  intro j hj
  have he := esymm_eq_of_moments x y (Fintype.card ι) h j (by have := Finset.mem_range.mp hj; omega)
  simp only [e,MvPolynomial.aeval_esymm_eq_multiset_esymm] at he
  rw [he]

theorem moment_image_eq (x y : ι→ℤ)
    (h : ∀ j≤Fintype.card ι,p x j=p y j) :
    Set.range x=Set.range y := by
  have he:=moment_polynomial_eq x y h
  ext a
  have hah := congrArg (Polynomial.eval a) he
  simp only [Polynomial.eval_multiset_prod,Multiset.map_map,Function.comp_apply,
    Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C] at hah
  constructor
  · rintro ⟨i,rfl⟩
    have hz : ((Finset.univ.val.map fun j=>x i-x j).prod)=0 := by
      apply Multiset.prod_eq_zero_iff.mpr
      exact Multiset.mem_map.mpr ⟨i,by simp,by simp⟩
    rw [hz] at hah
    obtain ⟨b,hb,hb'⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hah.symm)
    exact ⟨b,by omega⟩
  · rintro ⟨i,rfl⟩
    have hz : ((Finset.univ.val.map fun j=>y i-y j).prod)=0 := by
      apply Multiset.prod_eq_zero_iff.mpr
      exact Multiset.mem_map.mpr ⟨i,by simp,by simp⟩
    rw [hz] at hah
    obtain ⟨b,hb,hb'⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hah)
    exact ⟨b,by omega⟩

/-- The first r moments identify the set of r distinct selected integer indices. -/
theorem moment_finset_eq {S T : Finset ℤ} (hc : S.card=T.card)
    (hm : ∀ j≤S.card, (∑ i∈S,i^j) = ∑ i∈T,i^j) : S=T := by
  classical
  let equiv : S ≃ T := Fintype.equivOfCardEq (by simpa using hc)
  let x : S→ℤ := fun i=>i.val
  let y : S→ℤ := fun i=>(equiv i).val
  have h : ∀ j≤Fintype.card S,p x j=p y j := by
    intro j hj
    have hj' : j≤S.card := by simpa using hj
    unfold p
    rw [show (∑ i : S, (y i)^j) = ∑ i : T, (i.val)^j from equiv.sum_comp (fun i : T=>i.val^j)]
    simp only [x, Finset.univ_eq_attach]
    rw [Finset.sum_attach S (fun i : ℤ => i^j), Finset.sum_attach T (fun i : ℤ => i^j)]
    exact hm j hj'
  have he := moment_image_eq x y h
  ext a
  constructor
  · intro ha
    have hax : a∈Set.range x := ⟨⟨a,ha⟩,rfl⟩
    rw [he] at hax
    obtain ⟨i,hi⟩ := hax
    exact hi ▸ (equiv i).property
  · intro ha
    have hay : a∈Set.range y := ⟨equiv.symm ⟨a,ha⟩,by simp [y]⟩
    rw [←he] at hay
    obtain ⟨i,hi⟩ := hay
    exact hi ▸ i.property

theorem third_moment_reject (x : Fin 3→ℤ)
    (h1 : p x 1=6) (h2 : p x 2=14) (h3 : p x 3=35) : False := by
  have hE0 : e x 0=1 := by simp [e]
  have hE1 := newton_eval x 1
  have hE2 := newton_eval x 2
  have hE3 := newton_eval x 3
  have he1 : e x 1 = 6 := by
    have hh : (Finset.antidiagonal 1).filter (fun a=>a.1<1) = {(0,1)} := by decide
    rw [hh] at hE1
    norm_num [hE0,h1] at hE1 ⊢
    exact hE1
  have he2 : e x 2 = 11 := by
    have hh : (Finset.antidiagonal 2).filter (fun a=>a.1<2) = {(0,2),(1,1)} := by decide
    rw [hh] at hE2
    norm_num [hE0,he1,h1,h2] at hE2
    omega
  have hh : (Finset.antidiagonal 3).filter (fun a=>a.1<3) = {(0,3),(1,2),(2,1)} := by decide
  rw [hh] at hE3
  norm_num [hE0,he1,he2,h1,h2,h3] at hE3
  omega

/-- Equality through the smaller of the two disjoint difference sizes suffices,
after cancellation of common choices and equal total cardinality. -/
theorem moment_difference_eq {S T : Finset ℤ} (hc : S.card=T.card)
    (hm : ∀ j≤(S\T).card, (∑ i∈S,i^j) = ∑ i∈T,i^j) : S=T := by
  classical
  have hcard : (S\T).card=(T\S).card := by
    have h1 := Finset.card_sdiff_add_card_inter S T
    have h2 := Finset.card_sdiff_add_card_inter T S
    rw [Finset.inter_comm T S] at h2
    omega
  have hdiff : S\T=T\S := by
    apply moment_finset_eq hcard
    intro j hj
    have h1 := Finset.sum_sdiff (f:=fun i : ℤ=>i^j) (Finset.inter_subset_left : S∩T⊆S)
    have h2 := Finset.sum_sdiff (f:=fun i : ℤ=>i^j) (Finset.inter_subset_right : S∩T⊆T)
    have hs : S\(S∩T)=S\T := by ext i; simp
    have ht : T\(S∩T)=T\S := by ext i; simp
    rw [hs] at h1
    rw [ht] at h2
    linarith [hm j hj]
  ext a
  have he := Finset.ext_iff.mp hdiff a
  simp at he
  tauto

#print axioms moment_difference_eq
#print axioms moment_finset_eq
#print axioms third_moment_reject
#print axioms esymm_eq_of_moments
#print axioms moment_polynomial_eq
#print axioms moment_image_eq
end
end MomentNewtonReconstruction
