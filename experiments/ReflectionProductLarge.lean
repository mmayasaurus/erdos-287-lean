import ReflectionCRTUnique
open scoped BigOperators
namespace Erdos287

/-- Any two distinct primes above sqrt(M) already have product
> M. Hence no more than one starting site can pass a pair of
prescribed reflection path congruences. -/
theorem two_high_product_large (p q M:ℕ)
    (hp:M<p*p) (hq:M<q*q):M<p*q:=by
  rcases le_total p q with h|h
  · exact hp.trans_le (Nat.mul_le_mul_left p h)
  · rw [mul_comm]
    exact hq.trans_le (Nat.mul_le_mul_left q h)

theorem high_pair_reflection_start_unique (p q M x y:ℕ) (Lp Lq:List (ℤ×ℤ))
    (hp:p.Prime) (hq:q.Prime) (hne:p≠q)
    (hph:M<p*p) (hqh:M<q*q) (hx:x≤M) (hy:y≤M)
    (hpx:(p:ℤ)∣reflectPath Lp x) (hqx:(q:ℤ)∣reflectPath Lq x)
    (hpy:(p:ℤ)∣reflectPath Lp y) (hqy:(q:ℤ)∣reflectPath Lq y):x=y:=by
  have h1:∀ t∈({p,q}:Finset ℕ),t.Prime:=by
    intro t ht
    simp at ht
    rcases ht with rfl|rfl <;> assumption
  have hd:M<∏ t∈({p,q}:Finset ℕ),t:=by
    simpa [hne] using two_high_product_large p q M hph hqh
  let L:ℕ→List (ℤ×ℤ):=fun t=>if t=p then Lp else Lq
  have hX:∀ t∈({p,q}:Finset ℕ),(t:ℤ)∣reflectPath (L t) x:=by
    intro t ht
    simp at ht
    rcases ht with rfl|rfl
    · simpa [L] using hpx
    · simpa [L,hne.symm] using hqx
  have hY:∀ t∈({p,q}:Finset ℕ),(t:ℤ)∣reflectPath (L t) y:=by
    intro t ht
    simp at ht
    rcases ht with rfl|rfl
    · simpa [L] using hpy
    · simpa [L,hne.symm] using hqy
  exact reflection_path_crt_unique {p,q} L x y M h1 hx hy hd hX hY
#print axioms two_high_product_large
#print axioms high_pair_reflection_start_unique
end Erdos287
