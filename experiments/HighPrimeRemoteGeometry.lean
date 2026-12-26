import HighPrimeRemotePairs
open scoped BigOperators
/-- High-prime row switches can safely remove interior sites with two
selected neighbors, and replace them by omitted sites in the same row. -/
theorem high_prime_remote_geometry (S R O : Finset ℕ) (a b p k : ℕ)
    (hg : gapSafe S a b) (hp : 2<p)
    (hR : ∀ r∈R,a < p*r ∧ p*r < b ∧ p*r∈S ∧ p*r-1∈S ∧ p*r+1∈S)
    (hO : ∀ o∈O,p*o∉S)
    (hK : k≤R.card) (hOK : 3*k≤O.card+2)
    (v : ℕ→ZMod p) (hv : Set.InjOn v (↑O:Set ℕ)) :
    ∃ M : Finset (ℕ×ℕ),M.card=k ∧
      (∀ x∈M,x.1∈R ∧ x.2∈O) ∧
      Set.InjOn Prod.fst (↑M : Set (ℕ×ℕ)) ∧
      Set.InjOn Prod.snd (↑M : Set (ℕ×ℕ)) ∧
      (∀ x∈M,∀ y∈M,x≠y →
        v x.2-v x.1≠v y.2-v y.1 ∧ v x.2-v x.1≠ -(v y.2-v y.1)) ∧
      (∀ U⊆M,gapSafe (moveMask S (U.image fun x=>p*x.1) (U.image fun x=>p*x.2)) a b ∧
        (moveMask S (U.image fun x=>p*x.1) (U.image fun x=>p*x.2)).card=S.card) := by
  obtain ⟨M,hMc,hM,hi1,hi2,hdiff⟩ := remote_distinct_matching R O v k hv hK hOK
  refine ⟨M,hMc,hM,hi1,hi2,hdiff,?_⟩
  apply remote_cube_safe S a b (fun x=>p*x.1) (fun x=>p*x.2) M hg
  · intro x hx
    have hh := hR x.1 (hM x hx).1
    exact ⟨hh.1,hh.2.1,hh.2.2.1⟩
  · intro x hx; exact hO x.2 (hM x hx).2
  · intro x hx y hy he
    apply hi1 hx hy
    exact Nat.eq_of_mul_eq_mul_left (by omega) he
  · intro x hx y hy he
    apply hi2 hx hy
    exact Nat.eq_of_mul_eq_mul_left (by omega) he
  · intro x hx y hy he
    have hh := congrArg (fun n:ℕ=>n%p) he
    simp [Nat.add_mod,Nat.mod_eq_of_lt (show 1<p by omega)] at hh
  · intro x hx
    have hh := hR x.1 (hM x hx).1
    exact ⟨fun h=>False.elim (h hh.2.2.2.1),fun h=>False.elim (h hh.2.2.2.2)⟩
#print axioms high_prime_remote_geometry
