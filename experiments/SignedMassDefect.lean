module
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Basic
@[expose] public section
namespace Erdos287
open Finset
/-- Every nonzero normalized error in an integer congruence lies at
least one modulus away. This is the exact separation bridge between
modular row cancellation and quantitative mass estimates. -/
theorem integer_mass_separation (x D R : Nat) (hR : 0<R)
    (hmod : x%R=D%R) (hup : x<D+R) (hlo : D<x+R) :
    x=D := by
  have hx := Nat.mod_add_div x R
  have hd := Nat.mod_add_div D R
  by_contra h
  by_cases hq : x/R < D/R
  · have hh := Nat.mul_le_mul_left R (Nat.succ_le_of_lt hq)
    rw [Nat.mul_succ] at hh
    omega
  · have hhq : D/R<x/R := by
      by_contra hh
      have he : D/R=x/R := by omega
      rw [he] at hd
      omega
    have hh := Nat.mul_le_mul_left R (Nat.succ_le_of_lt hhq)
    rw [Nat.mul_succ] at hh
    omega
#print axioms integer_mass_separation
end Erdos287
namespace Erdos287
/-- Certifying the congruences at coprime factors combines the
spacing multiplicatively rather than additively. -/
theorem mass_separation_two (x D p q : Nat) (hp : 0<p) (hq : 0<q)
    (hc : p.Coprime q) (h1 : x%p=D%p) (h2 : x%q=D%q)
    (hu : x<D+p*q) (hl : D<x+p*q) : x=D := by
  apply integer_mass_separation x D (p*q) (Nat.mul_pos hp hq) _ hu hl
  exact (Nat.modEq_and_modEq_iff_modEq_mul hc).mp ⟨h1,h2⟩
#print axioms mass_separation_two
end Erdos287
namespace Erdos287
/-- A residual denominator L can only support L+1 distinct lattice
values on [0,1], or k+1 on any interval of integer width k.
If all sums are congruent mod R, this bounds their diversity. -/
theorem mass_lattice_count (S : Finset Nat) (a b R : Nat)
    (hR : 0<R) (h : ∀ x∈S,a≤x ∧ x≤b ∧ x%R=a%R) :
    S.card≤b/R+1-a/R := by
  classical
  have hinj : Set.InjOn (fun x : Nat => x/R) ↑S := by
    intro x hx y hy he
    have hx' := h x hx
    have hy' := h y hy
    have h1 := Nat.mod_add_div x R
    have h2 := Nat.mod_add_div y R
    change x/R=y/R at he; rw [he] at h1
    omega
  have hs : S.image (fun x=>x/R) ⊆ Finset.Icc (a/R) (b/R) := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_Icc.mpr ⟨Nat.div_le_div_right (h y hy).1,Nat.div_le_div_right (h y hy).2.1⟩
  rw [←Finset.card_image_of_injOn hinj]
  have hh := Finset.card_le_card hs
  rwa [Nat.card_Icc] at hh
#print axioms mass_lattice_count
end Erdos287
namespace Erdos287
/-- If D=C*L and the scaled error is smaller than 1/L in both
directions, C-divisibility turns the approximation into equality.
The hypotheses are written as cleared-denominator inequalities. -/
theorem residual_denominator_exact (x D C L : Nat) (hC : 0<C) (hL : 0<L)
    (hD : D=C*L) (hmod : x%C=D%C)
    (hu : L*x<L*D+D) (hl : L*D<L*x+D) : x=D := by
  have h1 : L*x<L*(D+C) := by
    rw [Nat.mul_add,Nat.mul_comm L C,←hD]
    exact hu
  have h2 : L*D<L*(x+C) := by
    rw [Nat.mul_add,Nat.mul_comm L C,←hD]
    exact hl
  exact integer_mass_separation x D C hC hmod
    (Nat.lt_of_mul_lt_mul_left h1) (Nat.lt_of_mul_lt_mul_left h2)
#print axioms residual_denominator_exact
end Erdos287
