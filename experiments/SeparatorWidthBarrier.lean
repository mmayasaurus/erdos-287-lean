module
public import Mathlib.Tactic
public import Mathlib.Data.Nat.GCD.BigOperators
public import Mathlib.NumberTheory.Chebyshev
@[expose] public section
namespace Erdos287
/-- Any interval of at least q consecutive integers contains a multiple
of q. Construct the first multiple at or above its start. -/
theorem consecutive_contains_multiple (a q L : ℕ)
    (hq : 0<q) (hL : q≤L) :
    ∃ d : ℕ,a≤d∧d<a+L∧q∣d := by
  let k := (a+q-1)/q
  have hdiv : (a+q-1)%q<q := Nat.mod_lt _ hq
  have hsum := Nat.mod_add_div (a+q-1) q
  refine ⟨q*k,?_,?_,dvd_mul_right _ _⟩ <;> dsimp [k] <;> omega

/-- If each side of a cut contains a consecutive run of length L,
every number ≤L divides their shared denominator budget. -/
theorem shared_grid_run (a b L A B : ℕ)
    (hA : ∀ d,a≤d→d<a+L→d∣A)
    (hB : ∀ d,b≤d→d<b+L→d∣B) :
    ∀ q,0<q→q≤L→q∣A.gcd B := by
  intro q hq hL
  obtain ⟨d,hl,hu,hd⟩ := consecutive_contains_multiple a q L hq hL
  obtain ⟨e,hl',hu',he⟩ := consecutive_contains_multiple b q L hq hL
  exact Nat.dvd_gcd (dvd_trans hd (hA d hl hu)) (dvd_trans he (hB e hl' hu'))

theorem shared_grid_lcm (a b L A B : ℕ)
    (hA : ∀ d,a≤d→d<a+L→d∣A)
    (hB : ∀ d,b≤d→d<b+L→d∣B) :
    (Finset.Icc 1 L).lcm id∣A.gcd B := by
  apply Finset.lcm_dvd
  intro q hq
  exact shared_grid_run a b L A B hA hB q (by have := Finset.mem_Icc.mp hq;omega)
    (Finset.mem_Icc.mp hq).2

/-- An abstract run count with total at least N/3 forces one run
of length at least floor(N/(3*(s+1))). -/
theorem run_pigeonhole (N s : ℕ) (L : List ℕ)
    (hcount : L.length≤s+1) (hsum : N≤3*L.sum) :
    N/(3*(s+1))=0∨∃ k∈L,N/(3*(s+1))≤k := by
  let r := N/(3*(s+1))
  by_cases hr : r=0
  · exact Or.inl hr
  right
  by_contra! h
  have hbound : ∀ k∈L,k≤r-1 := by intro k hk;have := h k hk;omega
  have aux : ∀ xs : List ℕ,(∀ k∈xs,k≤r-1)→xs.sum≤xs.length*(r-1) := by
    intro xs
    induction xs with
    | nil=>simp
    | cons k xs ih=>
      intro hxs
      have hk := hxs k (by simp)
      have hh := ih (fun v hv=>hxs v (by simp [hv]))
      simp only [List.sum_cons,List.length_cons,Nat.add_mul]
      omega
  have hsum' := aux L hbound
  have hsum'' : L.sum≤(s+1)*(r-1) := hsum'.trans (Nat.mul_le_mul_right _ hcount)
  have hdiv : (3*(s+1))*r≤N := Nat.mul_div_le _ _
  have hpos : 0<s+1 := by omega
  have he : (s+1)*(r-1)+(s+1)=(s+1)*r := by
    calc
      _ = (s+1)*(r-1)+(s+1)*1 := by simp
      _ = (s+1)*((r-1)+1) := by rw [Nat.mul_add]
      _ = (s+1)*r := by rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hr)]
  have hmul : 3*((s+1)*r)≤N := by simpa [Nat.mul_assoc] using hdiv
  omega
#print axioms consecutive_contains_multiple
#print axioms shared_grid_lcm
#print axioms run_pigeonhole
end Erdos287

namespace Erdos287
/-- If both sides contain a run of length at least L≥7, their shared
denominator grid has at least 2^L distinct residue positions.
Uses Mathlib's sharper existing LCM lower bound. -/
theorem shared_grid_exponential (a b L A B : ℕ)
    (hL : 7≤L) (hG : 0<A.gcd B)
    (hA : ∀ d,a≤d→d<a+L→d∣A)
    (hB : ∀ d,b≤d→d<b+L→d∣B) :
    2^L≤A.gcd B := by
  apply (Chebyshev.two_pow_le_lcmUpto hL).trans
  apply Nat.le_of_dvd hG
  exact shared_grid_lcm a b L A B hA hB
#print axioms shared_grid_exponential
end Erdos287
