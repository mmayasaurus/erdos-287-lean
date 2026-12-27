import Mathlib.Tactic
open scoped BigOperators
namespace Erdos287
/-- Croot's divisor witness reduction: any set of retained carriers
containing all required prime-power digits has LCM divisible by the
whole correction grid. This is finite, not a prime sieve theorem. -/
theorem grid_dvd_carrier_lcm (P C:Finset ℕ) (h:∀ q∈P,∃ d∈C,q∣d):
    P.lcm id∣C.lcm id := by
  apply Finset.lcm_dvd
  intro q hq
  obtain ⟨d,hd,hdiv⟩:=h q hq
  exact hdiv.trans (Finset.dvd_lcm hd)
/-- The two prime forms arising from a surviving carrier candidate
have determinant ±1, which guarantees no local shared-root factor. -/
theorem neighbor_two_form_determinant (A m a b:ℤ) (s:ℤ)
    (hs:s=1∨s= -1) (he:m*b=A*a+s) :
    ∀ z:ℤ,IsCoprime (m*z+a) (A*z+b) := by
  intro z
  rcases hs with rfl|rfl
  · refine ⟨-A,m,?_⟩
    linear_combination he
  · refine ⟨A,-m,?_⟩
    linear_combination -he
/-- One surviving carrier for every digit is enough; a base census
does not need to retain every candidate from the original pool. -/
theorem protected_grid_lcm (Q:ℕ) (P U F:Finset ℕ) (K:ℕ)
    (hQ:Q∣P.lcm id)
    (h:∀ q∈P,∃ d∈U,q∣d∧K*d∉F∧K*d-1∉F∧K*d+1∉F):
    Q∣(U.filter (fun d=>K*d∉F∧K*d-1∉F∧K*d+1∉F)).lcm id := by
  apply hQ.trans
  apply grid_dvd_carrier_lcm
  intro q hq
  obtain ⟨d,hd,hdiv,h0,h1,h2⟩:=h q hq
  exact ⟨d,Finset.mem_filter.mpr ⟨hd,h0,h1,h2⟩,hdiv⟩
#print axioms grid_dvd_carrier_lcm
#print axioms neighbor_two_form_determinant
#print axioms protected_grid_lcm
end Erdos287

