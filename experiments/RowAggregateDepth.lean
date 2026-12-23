module
public import BlockPrimePowerEquivalence
@[expose] public section
namespace Erdos287
/-- Group all sites carrying a prime power into one block. If the
whole reciprocal sum is one, the reduced denominator of that
group loses the level, because the other sites do not have it. -/
theorem prime_row_aggregate_loses_level (p e : ℕ) (A B : List ℕ)
    (hp : p.Prime) (he : 0<e)
    (hpos : ∀ b∈B,0<b) (hn : ∀ b∈B,¬p^e∣b)
    (hs : unitSum (A++B)=1) : ¬p^e∣(unitSum A).den := by
  intro hd
  rw [split_reduced_den_equal A B hs] at hd
  obtain ⟨b,hb,hdiv⟩ := unitSum_prime_power_has_site B p e hp he hpos hd
  exact hn b hb hdiv

/-- Grouping all same-prime sites gives an exact equivalence:
the entire list loses the given prime-power level iff the row
does, provided all other sites are below that level. -/
theorem prime_row_aggregate_equiv (p e : ℕ) (A B : List ℕ)
    (hp : p.Prime) (he : 0<e)
    (hpos : ∀ b∈B,0<b) (hn : ∀ b∈B,¬p^e∣b) :
    (p^e∣(unitSum (A++B)).den) ↔ p^e∣(unitSum A).den := by
  have hrest : ¬p^e∣(unitSum B).den := fun hd => by
    obtain ⟨b,hb,hdiv⟩ := unitSum_prime_power_has_site B p e hp he hpos hd
    exact hn b hb hdiv
  have helper (r s : Rat) (h : p^e∣r.den.lcm s.den) (hs : ¬p^e∣s.den) : p^e∣r.den := by
    have hv := (hp.pow_dvd_iff_le_factorization (Nat.lcm_ne_zero r.den_nz s.den_nz)).mp h
    rw [Nat.factorization_lcm r.den_nz s.den_nz] at hv
    change e≤max (r.den.factorization p) (s.den.factorization p) at hv
    rcases le_max_iff.mp hv with hl|hr
    · exact (hp.pow_dvd_iff_le_factorization r.den_nz).mpr hl
    · exact False.elim (hs ((hp.pow_dvd_iff_le_factorization s.den_nz).mpr hr))
  constructor
  · intro hd
    rw [unitSum_append A B] at hd
    exact helper _ _ (dvd_trans hd (Rat.add_den_dvd_lcm _ _)) hrest
  · intro hd
    have hdiff : unitSum (A++B)-unitSum B=unitSum A := by
      rw [unitSum_append A B,add_sub_cancel_right]
    have hD := Rat.sub_den_dvd_lcm (unitSum (A++B)) (unitSum B)
    rw [hdiff] at hD
    exact helper _ _ (dvd_trans hd hD) hrest

#print axioms prime_row_aggregate_loses_level
#print axioms prime_row_aggregate_equiv
end Erdos287
