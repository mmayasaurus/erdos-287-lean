import WeightedStripCount
open scoped BigOperators
namespace Erdos287

/-- A universal independent weight floor implies a weighted
occupancy argument needs more than d/P of the total. In a model
whose guarantee is at most b/2 of the total, bP>2d is necessary.
The statement concerns the contact-only model, not the prime
distribution theorem itself. -/
theorem weighted_contact_threshold {I:Type*} [DecidableEq I]
    (J:Finset I) (P d:ℕ) (w:I→ℚ) (x:I→ℕ)
    (hP:0<P) (hd:0<d) (hDP:d≤P)
    (b:ℚ) (hW:0<∑ i∈J,w i)
    (hforce:∀ S⊆J, (∀ i∈S,∀ j∈S,x i≤x j→x j-x i<d∨P-d<x j-x i)→
        (∑ i∈S,w i)<b/2*(∑ i∈J,w i)) :
    2*(d:ℚ)<b*P := by
  obtain ⟨t,ht,hm,hg⟩:=weighted_contact_strip J P d w x hP hd hDP
  let S:=J.filter (fun i=>(x i+t)%P<d)
  have h := hforce S (Finset.filter_subset _ _) hg
  have hPq:(0:ℚ)<P:=by exact_mod_cast hP
  have hh:=mul_lt_mul_of_pos_left h hPq
  change (d:ℚ)*(∑ i∈J,w i)≤(P:ℚ)*(∑ i∈S,w i) at hm
  have hstrict:(d:ℚ)*(∑ i∈J,w i)<(b*P/2)*(∑ i∈J,w i):=by
    convert lt_of_le_of_lt hm hh using 1 <;> ring
  have he := (lt_of_mul_lt_mul_right hstrict hW.le)
  linarith

theorem ordinary_half_level_insufficient {I:Type*} [DecidableEq I]
    (J:Finset I) (P d:ℕ) (w:I→ℚ) (x:I→ℕ)
    (hP:0<P) (hd:0<d) (hDP:d≤P) (hband:P<4*d)
    (hW:0<∑ i∈J,w i) :
    ¬ (∀ S⊆J,(∀ i∈S,∀ j∈S,x i≤x j→x j-x i<d∨P-d<x j-x i)→
        (∑ i∈S,w i)<(1/2:ℚ)/2*(∑ i∈J,w i)) := by
  intro h
  have hh:=weighted_contact_threshold J P d w x hP hd hDP (1/2) hW h
  have he:(P:ℚ)<4*d:=by exact_mod_cast hband
  linarith

#print axioms weighted_contact_threshold
#print axioms ordinary_half_level_insufficient
end Erdos287
