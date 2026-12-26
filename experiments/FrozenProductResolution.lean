import FrozenProductSupport
open scoped BigOperators
/-- If the modulus quantum is finer than a single admissible step,
it may remain sparse. Conversely, a modulus large enough to beat
the one-term approximation error has full support on the interval.
Thus approximate mass plus a huge joint modulus alone cannot bypass
the exact feasibility problem. -/
theorem modulus_resolution_full_support (S : Finset ℕ) (D m a : ℕ)
    (hD : 0<D) (ha : 0<a) (hm : D<a*m)
    (hS : ∀ n∈S,a≤n ∧ n≤D) :
    S.filter (fun n=>¬m∣D/n)=S := by
  classical
  apply Finset.filter_true_of_mem
  intro n hn hdiv
  obtain ⟨han,hnD⟩ := hS n hn
  have hnpos : 0<n := ha.trans_le han
  have hq : 0<D/n := by
    exact Nat.div_pos hnD hnpos
  obtain ⟨k,hk⟩ := hdiv
  have hkpos : 0<k := by
    by_contra h; have : k=0 := by omega
    simp [this] at hk
    omega
  have hmk : m≤m*k := by simpa using Nat.mul_le_mul_left m hkpos
  have hnd : n*(D/n)≤D := Nat.mul_div_le D n
  have h1 := Nat.mul_le_mul han (show m≤D/n by omega)
  omega

#print axioms modulus_resolution_full_support
