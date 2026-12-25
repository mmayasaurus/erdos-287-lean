module
public import AlternatingRunRow
@[expose] public section
namespace Erdos287
open Finset

/-- A nondecreasing carrier-count map has interval fibers. If both
extreme switch positions satisfy the same unique prefix condition,
every position between them must satisfy it as well. -/
theorem monotone_count_fiber_interval (f : ℕ→ℕ) (hf : Monotone f)
    (a b m k : ℕ) (ha : f a=k) (hb : f b=k)
    (ham : a≤m) (hmb : m≤b) : f m=k := by
  exact le_antisymm (hb ▸ hf hmb) (ha ▸ hf ham)

theorem conditional_row_interval (p c t K : ℕ) [Fact p.Prime]
    (hc : 0<c) (hK : c+t≤K+1) (hkp : K<p) (hh : K^(t-1)<p)
    (f : ℕ→ℕ) (hf : Monotone f) (a b m : ℕ)
    (ha : f a≤t) (hb : f b≤t) (ham : a≤m) (hmb : m≤b)
    (outside target : ZMod p)
    (h1 : outside+arPrefix p c (f a)=target)
    (h2 : outside+arPrefix p c (f b)=target) :
    outside+arPrefix p c (f m)=target := by
  have he := arConditional_unique p c t K hc hK hkp hh outside target (f a) (f b) ha hb h1 h2
  have hm := monotone_count_fiber_interval f hf a b m (f a) rfl he.symm ham hmb
  rwa [hm]

/-- All conditional switch restrictions represented by intervals can be
intersected through their endpoints, with no Cartesian-product enumeration. -/
theorem intersect_switch_intervals (I : Finset ℕ) (lo hi : ℕ→ℕ) (a b : ℕ)
    (hI : I.Nonempty) (hl : ∀ i∈I, lo i≤a) (hu : ∀ i∈I,b≤hi i)
    (ha : a∈I.image lo) (hb : b∈I.image hi) :
    (∃ m,∀ i∈I,lo i≤m∧m≤hi i) ↔ a≤b := by
  constructor
  · rintro ⟨m,hm⟩
    obtain ⟨i,hi',rfl⟩ := mem_image.mp ha
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
    exact (hm i hi').1.trans (hm j hj).2
  · intro h
    exact ⟨a,fun i hi' => ⟨hl i hi',h.trans (hu i hi')⟩⟩

#print axioms conditional_row_interval
#print axioms intersect_switch_intervals
end Erdos287
