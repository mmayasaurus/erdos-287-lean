import ParityLiftBarrier
import Mathlib.Tactic
open scoped BigOperators
namespace ParityCarrierDisjoint
open Classical
noncomputable def evenSupport {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ι→ℕ) (p : ℕ) : Finset ι := Finset.univ.filter fun i=>∃ d∈({n i,n i+1}:Finset ℕ),d%2=0 ∧ p∣d
/-- Large distinct primes cannot have a common even carrier in a
bounded adjacent-switch branch: each switch has exactly one even site. -/
theorem even_carrier_support_disjoint {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n : ι→ℕ) (M p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hne : p≠q)
    (hbig : M<p*q) (hpos : ∀ i,0<n i) (hmax : ∀ i,n i+1≤M) :
    Disjoint (evenSupport n p) (evenSupport n q) := by
  unfold evenSupport
  apply Finset.disjoint_left.mpr
  intro i hi hj
  obtain ⟨d,hd,he,hpd⟩ := (Finset.mem_filter.mp hi).2
  obtain ⟨e,he',hee,hqe⟩ := (Finset.mem_filter.mp hj).2
  have hd' : d=n i∨d=n i+1 := by simpa using hd
  have he'' : e=n i∨e=n i+1 := by simpa using he'
  have hde : d=e := by rcases hd' with rfl|rfl <;> rcases he'' with rfl|rfl <;> omega
  subst e
  apply ParityLiftBarrier.large_prime_carrier_unique M d p q _ _ hp hq hne hbig hpd hqe
  · have := hpos i
    rcases hd' with rfl|rfl <;> omega
  · have := hmax i
    rcases hd' with rfl|rfl <;> omega
#print axioms even_carrier_support_disjoint
end ParityCarrierDisjoint
