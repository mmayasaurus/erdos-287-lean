module
public import TerminalPairRecurrence
@[expose] public section
namespace Erdos287

/-- Any adjacent pair with difference one or two must have its full LCM
    represented in the complementary list, not just when the pair is terminal. -/
theorem adjacent_pair_cover (pre post : List Nat) (a b : Nat)
    (ha : 0 < a) (hb : a < b) (hgap : b ≤ a+2)
    (hpos : ∀ d ∈ pre++post, 0 < d)
    (hs : unitSum (pre++[a,b]++post) = 1) :
    a ∣ listLCM (pre++post) ∧ b ∣ listLCM (pre++post) := by
  apply terminal_gap_pair_cover (pre++post) a b ha hb hgap hpos
  simp only [unitSum_append] at hs ⊢
  rw [Rat.add_assoc, Rat.add_comm (unitSum post), ← Rat.add_assoc]
  exact hs

/-- In particular, if a prime power divides at least one member of an adjacent
    pair with distance at most two, it must occur outside the pair too. -/
theorem adjacent_pair_prime_power_recurs (pre post : List Nat) (a b p e : Nat)
    (ha : 0 < a) (hb : a < b) (hgap : b ≤ a+2)
    (hp : p.Prime) (he : 0 < e)
    (hpos : ∀ d ∈ pre++post, 0 < d)
    (hs : unitSum (pre++[a,b]++post) = 1) (hdiv : p^e ∣ a ∨ p^e ∣ b) :
    ∃ d ∈ pre++post, p^e ∣ d := by
  obtain ⟨h₁,h₂⟩ := adjacent_pair_cover pre post a b ha hb hgap hpos hs
  apply prime_power_lcm_member _ p e hp he hpos
  rcases hdiv with h | h
  · exact Nat.dvd_trans h h₁
  · exact Nat.dvd_trans h h₂

#print axioms adjacent_pair_cover
#print axioms adjacent_pair_prime_power_recurs
end Erdos287
