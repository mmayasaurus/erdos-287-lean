import ProtectedHighCarrierLayer
import SlopedForbiddenBudget
open scoped BigOperators
namespace Erdos287
/-- A lower active row cannot reuse an earlier active denominator
with a strictly larger maximum prime power. This exact separation does
not require a cardinality bound on the previous active sites. -/
theorem isolated_active_sites_ne (x y p j q k:ℕ)
    (hp:p.Prime) (hq:q.Prime)
    (hx:x.factorization p=j)
    (hxmax:∀ r:ℕ,r.Prime → r ≠ p → r^(x.factorization r)<p^j)
    (hy:y.factorization q=k)
    (hymax:∀ r:ℕ,r.Prime → r ≠ q → r^(y.factorization r)<q^k)
    (horder:p^j<q^k):x≠y := by
  intro hxy
  by_cases h:p=q
  · subst q
    rw [hxy,hy] at hx
    rw [←hx] at horder
    exact (Nat.lt_irrefl _) horder
  · have ht:=hxmax q hq (Ne.symm h)
    rw [hxy,hy] at ht
    exact (not_lt_of_ge horder.le) ht

theorem lower_partner_avoids_earlier_active (x y p j q k:ℕ)
    (hq:q.Prime) (hmax:∀ r:ℕ,r.Prime → r^(x.factorization r)<p^j)
    (hy:y.factorization q=k) (horder:p^j<q^k):x≠y := by
  intro h
  have ht:=hmax q hq
  rw [h,hy] at ht
  exact (not_lt_of_ge horder.le) ht

/-- The more expensive cross-row collision tests can ignore all earlier
active sites; only the already chosen lower partners can interfere. -/
theorem lower_pair_avoids_earlier_active_set
    (S:Finset ℕ) (x y p j:ℕ) (hp:p.Prime)
    (hx:x.factorization p=j)
    (hxmax:∀ r:ℕ,r.Prime → r ≠ p → r^(x.factorization r)<p^j)
    (hymax:∀ r:ℕ,r.Prime → r^(y.factorization r)<p^j)
    (hS:∀ d∈S,∃ q k:ℕ,q.Prime∧d.factorization q=k∧p^j<q^k):
    Disjoint ({x,y}:Finset ℕ) S := by
  apply Finset.disjoint_left.mpr
  intro z hz hzS
  obtain ⟨q,k,hq,hval,hord⟩:=hS z hzS
  rcases Finset.mem_insert.mp hz with rfl|h
  · by_cases h:p=q
    · subst q
      rw [hx] at hval
      rw [←hval] at hord
      exact (Nat.lt_irrefl _) hord
    · have ht:=hxmax q hq (Ne.symm h)
      rw [hval] at ht
      exact (not_lt_of_ge hord.le) ht
  · have he:z=y:=Finset.mem_singleton.mp h
    subst z
    have ht:=hymax q hq
    rw [hval] at ht
    exact (not_lt_of_ge hord.le) ht
#print axioms isolated_active_sites_ne
#print axioms lower_partner_avoids_earlier_active
#print axioms lower_pair_avoids_earlier_active_set
end Erdos287
