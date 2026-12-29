import CompactPowerPole
import CompactCoverProduct
open scoped BigOperators
namespace Erdos287.CompactPole

theorem power_product_dvd (V:Finset ℕ) (r:ℕ→ℕ) (D:ℕ)
    (hp:∀ p∈V,p.Prime) (hd:∀ p∈V,p^(r p)∣D) :
    (∏ p∈V,p^(r p))∣D := by
  have hc:(↑V:Set ℕ).Pairwise (fun p q=>IsCoprime ((p^(r p):ℕ):ℤ) ((q^(r q):ℕ):ℤ)):=by
    intro p h1 q h2 hpq
    apply Nat.Coprime.isCoprime
    exact (((Nat.coprime_primes (hp p h1) (hp q h2)).2 hpq).pow_left _).pow_right _
  have hh:(∏ p∈V,((p^(r p):ℕ):ℤ))∣(D:ℤ):=
    Finset.prod_dvd_of_coprime hc (fun p h=>by exact_mod_cast hd p h)
  rw [←Nat.cast_prod] at hh
  exact_mod_cast hh

/-- Each vertex can carry its full certified power rather than merely a prime. -/
theorem power_cover_bound (V:Finset ℕ) (r:ℕ→ℕ) (E:List (ℕ×ℕ)) (D B:ℕ)
    (hprime:∀ p∈V,p.Prime)
    (hv:∀ e∈E,e.1∈V∧e.2∈V)
    (hreq:∀ e∈E,e.1^(r e.1)∣D∨e.2^(r e.2)∣D)
    (hb:∀ C∈V.powerset,(∀ e∈E,e.1∈C∨e.2∈C)→B≤∏ p∈C,p^(r p))
    (hD:0<D) : B≤D := by
  let C:=V.filter (fun p=>p^(r p)∣D)
  have hC:C⊆V:=Finset.filter_subset _ _
  have he:∀ e∈E,e.1∈C∨e.2∈C:=by
    intro e he
    rcases hreq e he with h|h
    · exact Or.inl (Finset.mem_filter.mpr ⟨(hv e he).1,h⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨(hv e he).2,h⟩)
  exact (hb C (Finset.mem_powerset.mpr hC) he).trans
    (Nat.le_of_dvd hD (power_product_dvd C r D (fun p hp=>hprime p (hC hp))
      (fun p hp=>(Finset.mem_filter.mp hp).2)))

#print axioms power_product_dvd
#print axioms power_cover_bound
end Erdos287.CompactPole
