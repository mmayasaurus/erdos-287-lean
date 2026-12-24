module
public import RowAggregateDepth
public import PartitionPeak
@[expose] public section
namespace Erdos287

/-- A prime-power denominator-level present at a prefix persists
through all later cuts until a newly selected denominator can
carry that level. No bound on the length of the intervening block. -/
theorem prefix_level_persists (A B : List Nat) (p e : Nat)
    (hp : p.Prime) (he : 0<e)
    (hB : ∀ d∈B,0<d) (hn : ∀ d∈B,¬p^e∣d)
    (hA : p^e∣(unitSum A).den) :
    p^e∣(unitSum (A++B)).den :=
  (prime_row_aggregate_equiv p e A B hp he hB hn).mpr hA

/-- In a unit sum, a persistent level must have a future selected
denominator carrying it; otherwise the final sum cannot equal one. -/
theorem prefix_level_future_site (A B : List Nat) (p e : Nat)
    (hp : p.Prime) (he : 0<e)
    (hB : ∀ d∈B,0<d) (hA : p^e∣(unitSum A).den)
    (hs : unitSum (A++B)=1) :
    ∃ d∈B,p^e∣d := by
  rw [split_reduced_den_equal A B hs] at hA
  exact unitSum_prime_power_has_site B p e hp he hB hA

/-- If there are no interior carriers, the matching prefix and
suffix cuts have exactly the same prime-power activity. -/
theorem cut_transport_across_empty_band (A B C : List Nat) (p e : Nat)
    (hp : p.Prime) (he : 0<e)
    (hB : ∀ d∈B,0<d) (hn : ∀ d∈B,¬p^e∣d)
    (hs : unitSum (A++B++C)=1) :
    (p^e∣(unitSum A).den) ↔ (p^e∣(unitSum C).den) := by
  have h := prime_row_aggregate_equiv p e A B hp he hB hn
  rw [split_reduced_den_equal (A++B) C hs] at h
  exact h.symm

/-- A whole scale band with no site carrying a given level cannot
repair that level, even if the tail begins much farther away. -/
theorem cut_level_cannot_disappear (A B C : List Nat) (p e : Nat)
    (hp : p.Prime) (he : 0<e)
    (hB : ∀ d∈B,0<d) (hn : ∀ d∈B,¬p^e∣d)
    (hC : ∀ d∈C,0<d) (hA : p^e∣(unitSum A).den)
    (hs : unitSum (A++B++C)=1) : ∃ d∈C,p^e∣d := by
  have h := prefix_level_persists A B p e hp he hB hn hA
  exact prefix_level_future_site (A++B) C p e hp he hC h hs

#print axioms prefix_level_persists
#print axioms prefix_level_future_site
#print axioms cut_transport_across_empty_band
#print axioms cut_level_cannot_disappear
end Erdos287
