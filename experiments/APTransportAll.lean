module
public import APTransportProduct
@[expose] public section
namespace Erdos287
open Finset
open scoped BigOperators

theorem triple_unitSum_swap (a b c : ℕ) :
    unitSum [a,b,c] = unitSum [b,a,c] := by
  simp only [unitSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Rat.add_zero]
  ac_rfl

theorem triple_unitSum_cycle (a b c : ℕ) :
    unitSum [a,b,c] = unitSum [c,a,b] := by
  simp only [unitSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Rat.add_zero]
  ac_rfl

/-- Any prime occurring in a short AP, larger than its span, survives. -/
theorem short_AP_prime_survives (a b c p : ℕ) (hp : p.Prime)
    (ha : 0<a) (hab : a<b) (hbc : b<c) (hspan : c-a<p)
    (h : p∣a ∨ p∣b ∨ p∣c) : p∣(unitSum [a,b,c]).den := by
  have hb : 0<b := by omega
  have hc : 0<c := by omega
  have hnab : ¬(p∣a ∧ p∣b) := by
    rintro ⟨hpa,hpb⟩
    have hh := common_divisor_le_span a b p (b-a) hab (by rfl) hpa hpb
    omega
  have hnac : ¬(p∣a ∧ p∣c) := by
    rintro ⟨hpa,hpc⟩
    have hh := common_divisor_le_span a c p (c-a) (by omega) (by rfl) hpa hpc
    omega
  have hnbc : ¬(p∣b ∧ p∣c) := by
    rintro ⟨hpb,hpc⟩
    have hh := common_divisor_le_span b c p (c-b) hbc (by rfl) hpb hpc
    omega
  rcases h with hpa|hpb|hpc
  · exact triple_prime_survives a b c p hp ha hb hc hpa
      (fun h => hnab ⟨hpa,h⟩) (fun h => hnac ⟨hpa,h⟩)
  · rw [triple_unitSum_swap]
    exact triple_prime_survives b a c p hp hb ha hc hpb
      (fun h => hnab ⟨h,hpb⟩) (fun h => hnbc ⟨hpb,h⟩)
  · rw [triple_unitSum_cycle]
    exact triple_prime_survives c a b p hp hc ha hb hpc
      (fun h => hnac ⟨h,hpc⟩) (fun h => hnbc ⟨h,hpc⟩)

/-- All distinct primes larger than the triple's span must divide
the exterior LCM if the whole reciprocal sum is one. -/
theorem short_AP_transport_product (a b c L : ℕ) (ys : List ℕ) (P : Finset ℕ)
    (ha : 0<a) (hab : a<b) (hbc : b<c)
    (hP : ∀ p∈P, p.Prime ∧ c-a<p ∧ (p∣a ∨ p∣b ∨ p∣c))
    (hL : 0<L) (hy : ∀ d∈ys, 0<d ∧ d∣L)
    (he : unitSum ([a,b,c]++ys)=1) : (∏ p∈P,p)∣L := by
  have hprod : (∏ p∈P,(p : ℤ))∣(L : ℤ) := by
    apply Finset.prod_dvd_of_coprime
    · intro p hp q hq hne
      apply Nat.isCoprime_iff_coprime.mpr
      exact (hP p hp).1.coprime_iff_not_dvd.mpr
        (fun hd => hne (((hP q hq).1.dvd_iff_eq (hP p hp).1.ne_one).mp hd).symm)
    · intro p hp
      obtain ⟨hprime,hspan,h⟩ := hP p hp
      have hs := short_AP_prime_survives a b c p hprime ha hab hbc hspan h
      rw [split_reduced_den_equal [a,b,c] ys he] at hs
      exact_mod_cast dvd_trans hs (reduced_den_divides_common_multiple ys L hL
        (fun d hd => (hy d hd).1) (fun d hd => (hy d hd).2))
  have hcst : ((∏ p∈P,p : ℕ) : ℤ) = ∏ p∈P,(p : ℤ) := by push_cast; rfl
  rw [← hcst] at hprod
  exact_mod_cast hprod

#print axioms short_AP_prime_survives
#print axioms short_AP_transport_product
end Erdos287
