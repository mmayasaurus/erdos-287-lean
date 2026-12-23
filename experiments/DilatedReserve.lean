module
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Union
@[expose] public section
namespace Erdos287
open Finset

/-- Consecutive large dilation factors cannot have overlapping products
with small positive cofactors, since their gcd divides their difference. -/
theorem large_dilations_disjoint (a b u v Q k : ℕ)
    (ha : k*Q<a) (hab : a<b) (hd : b-a≤k)
    (hu : 0<u ∧ u≤Q) (hv : 0<v ∧ v≤Q) :
    a*u≠b*v := by
  intro h
  let g := Nat.gcd a b
  have hg : g∣a := Nat.gcd_dvd_left _ _
  have hgb : g∣b := Nat.gcd_dvd_right _ _
  have hdiff : g∣b-a := Nat.dvd_sub hgb hg
  have hgl : g≤k := (Nat.le_of_dvd (by omega) hdiff).trans hd
  have hcop : Nat.Coprime (a/g) (b/g) := Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left b (by omega : 0<a))
  have hdiv : a/g ∣ v := by
    have H : (a/g)*u=(b/g)*v := by
      have e : (a/g*u)*g=(b/g*v)*g := by
        calc
          _ = (a/g*g)*u := by ac_rfl
          _ = a*u := by rw [Nat.div_mul_cancel hg]
          _ = b*v := h
          _ = (b/g*g)*v := by rw [Nat.div_mul_cancel hgb]
          _ = _ := by ac_rfl
      have hgpos : 0<g := Nat.gcd_pos_of_pos_left _ (by omega)
      exact Nat.eq_of_mul_eq_mul_right hgpos e
    have h' : a/g ∣ (b/g)*v := ⟨u,H.symm⟩
    exact hcop.dvd_mul_left.mp h'
  have hle : a/g≤Q := (Nat.le_of_dvd hv.1 hdiv).trans hv.2
  have hmul := Nat.mul_le_mul hle hgl
  rw [Nat.div_mul_cancel hg] at hmul
  rw [Nat.mul_comm Q k] at hmul
  omega

/-- A family of disjoint reserves indexed by more than the number of
prescribed sites necessarily includes a reserve untouched by all of them. -/
theorem untouched_reserve (I P : Finset ℕ) (R : ℕ→Finset ℕ)
    (hd : ∀ i∈I,∀ j∈I,i≠j → Disjoint (R i) (R j))
    (hcard : P.card<I.card) : ∃ i∈I,Disjoint (R i) P := by
  classical
  by_contra h
  have hnon : ∀ i∈I,∃ p∈P,p∈R i := by
    intro i hi
    by_contra hh
    apply h
    refine ⟨i,hi,Finset.disjoint_left.mpr ?_⟩
    intro p hp hpP
    exact hh ⟨p,hpP,hp⟩
  let f : ℕ→ℕ := fun i=>if hi : i∈I then Classical.choose (hnon i hi) else 0
  have hf (i : ℕ) (hi : i∈I) : f i∈P ∧ f i∈R i := by
    simpa [f,hi] using Classical.choose_spec (hnon i hi)
  have hinj : Set.InjOn f (↑I:Set ℕ) := by
    intro i hi j hj he
    by_contra hne
    exact Finset.disjoint_left.mp (hd i hi j hj hne) (hf i hi).2 (he.symm ▸ (hf j hj).2)
  have hsub : I.image f⊆P := by
    intro p hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    exact (hf i hi).1
  have hle := card_le_card hsub
  rw [card_image_of_injOn hinj] at hle
  omega

#print axioms large_dilations_disjoint
#print axioms untouched_reserve
end Erdos287
