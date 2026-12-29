import CompactPrimeGridContact
namespace Erdos287.CompactPole
/-- The two contacts force at least one prime factor in the
reduced denominator, regardless of other arithmetic conditions. -/
theorem grid_contact_prime_factor (S:Finset ℕ) (a M p q m n x:ℕ)
    (hp:p.Prime) (hq:q.Prime) (hm:M/p≤m) (hn:M/q≤n)
    (hbp:poleBudget m<p) (hbq:poleBudget n<q)
    (hS:∀ d∈S,0<d∧d≤M) (hg:compactGapSafe S a M)
    (hax:a≤x) (hxM:x<M) (hpx:p∣x) (hqx:q∣x+1) :
    p∣(gridMass S).den ∨ q∣(gridMass S).den := by
  by_contra! h
  exact prime_grid_contact S a M p q m n (gridMass S).den x hp hq h.1 h.2
    hm hn hbp hbq hS hg hax hxM hpx hqx dvd_rfl

theorem rb_prime_disjunction (S:Finset ℕ)
    (hS:S⊆Finset.Icc 350 1600) (hg:compactGapSafe S 350 1600) :
    1093∣(gridMass S).den ∨ 547∣(gridMass S).den := by
  refine grid_contact_prime_factor S 350 1600 1093 547 1 2 1093
    (by norm_num) (by norm_num) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) ?_ hg
    (by decide) (by decide) dvd_rfl (by decide)
  intro d hd
  have hh:=Finset.mem_Icc.mp (hS hd)
  omega
#print axioms grid_contact_prime_factor
#print axioms rb_prime_disjunction
end Erdos287.CompactPole
