import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
open scoped BigOperators
namespace ParityCertificates

/-- A locally derived parity equation is represented over F₂. -/
def eval {ι : Type*} [Fintype ι] (w x : ι→ZMod 2) : ZMod 2 := ∑ i,w i*x i

/-- Add any number of locally sound equations. If their left sides
cancel while their right sides sum to one, no assignment exists. -/
theorem parity_certificate {ι J : Type*} [Fintype ι] [Fintype J]
    (w : J→ι→ZMod 2) (b : J→ZMod 2)
    (hc : ∀ i, (∑ j,w j i)=0)
    (hb : (∑ j,b j)=1) :
    ¬ ∃ x : ι→ZMod 2,∀ j,eval (w j) x=b j := by
  rintro ⟨x,hx⟩
  have h : (∑ j,eval (w j) x) = ∑ j,b j := Finset.sum_congr rfl fun j _=>hx j
  unfold eval at h
  rw [Finset.sum_comm] at h
  simp_rw [←Finset.sum_mul,hc,zero_mul] at h
  simp [hb] at h

/-- Each equation can be certified directly on a small allowed mask
menu, rather than enumerate the full global cube. -/
theorem local_transfer {ι J : Type*} [Fintype ι] [Fintype J]
    (w : J→ι→ZMod 2) (b : J→ZMod 2)
    (ok : J→(ι→ZMod 2)→Prop)
    (hs : ∀ j x,ok j x→eval (w j) x=b j)
    (hc : ∀ i, (∑ j,w j i)=0)
    (hb : (∑ j,b j)=1) :
    ¬ ∃ x : ι→ZMod 2,∀ j,ok j x := by
  rintro ⟨x,hx⟩
  exact parity_certificate w b hc hb ⟨x,fun j=>hs j x (hx j)⟩

#print axioms parity_certificate
#print axioms local_transfer
end ParityCertificates
