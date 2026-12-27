import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.ModEq
open scoped BigOperators
namespace Erdos287

/-- The adjusted gain of a move subtracts the change of the
row-count potential. A chain of incremental moves transfers
its divisibility to the endpoint configurations. -/
theorem row_potential_chain {α:Type*} (w φ:α→ℤ) (G:ℤ)
    (x:α) (ys:List α)
    (h: List.IsChain (fun a b=>G∣w b-w a-(φ b-φ a)) (x::ys)) :
    G∣w ((x::ys).getLast (by simp))-w x-
      (φ ((x::ys).getLast (by simp))-φ x) := by
  induction ys generalizing x with
  | nil => simp
  | cons y ys ih =>
    rw [List.isChain_cons_cons] at h
    have h2:=ih y h.2
    have hsum:=dvd_add h.1 h2
    simp only [List.getLast_cons_cons] at ⊢
    convert hsum using 1 <;> ring

/-- Label-count coefficients can be represented by a potential
on a site, so summing the adjusted site values gives the
full simultaneous count-and-mass congruence. -/
theorem row_potential_sum {α:Type*} [DecidableEq α]
    (S T:Finset α) (W P:α→ℤ) (G R:ℤ)
    (hS:∀ s∈S,G∣W s-P s-R)
    (hT:∀ t∈T,G∣W t-P t-R)
    (hc:S.card=T.card) :
    G∣(∑ s∈S,W s)-(∑ t∈T,W t)-((∑ s∈S,P s)-(∑ t∈T,P t)) := by
  have h1:=Finset.dvd_sum hS
  have h2:=Finset.dvd_sum hT
  have hd:=dvd_sub h1 h2
  simp only [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,hc] at hd
  convert hd using 1 <;> ring

/-- A forest potential may leave zero residual divisors, in
which case the exact mass is fixed by the count potential. -/
theorem row_potential_zero {α:Type*} (w φ:α→ℤ)
    (x:α) (ys:List α)
    (h:List.IsChain (fun a b=>(0:ℤ)∣w b-w a-(φ b-φ a)) (x::ys)) :
    w ((x::ys).getLast (by simp))-w x=
      φ ((x::ys).getLast (by simp))-φ x := by
  have he:=row_potential_chain w φ 0 x ys h
  simpa [sub_eq_zero] using he

#print axioms row_potential_chain
#print axioms row_potential_sum
#print axioms row_potential_zero
end Erdos287
