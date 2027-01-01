import CompactSieveDivisorEnvelope
import CompactWeightedContactDebt
open scoped BigOperators
namespace Erdos287.CompactPole
set_option maxHeartbeats 0

/-- The precise occupied-group surplus of the published 26-group
moment bound forces positive good weight with a numerical margin.
This does not assert the moment bound itself. -/
theorem peng26_weight_fraction {I:Type*} [DecidableEq I]
    (C:Finset I) (w y:I→ℝ)
    (hw:∀ i∈C,0≤w i) (hy:∀ i∈C,y i≤26)
    (hm: (26/3.7133:ℝ)*(∑ i∈C,w i)≤∑ i∈C,w i*y i):
    (9/100000:ℝ)*(∑ i∈C,w i)≤∑ i∈C.filter (fun i=>7<y i),w i := by
  have h:=weighted_good_fraction C w y 7 26 hw hy
  have h0:0≤∑ i∈C,w i:=Finset.sum_nonneg hw
  have hconst:(19:ℝ)*(9/100000)≤26/3.7133-7:=by norm_num
  have hh:=mul_le_mul_of_nonneg_right hconst h0
  nlinarith

/-- Given the actual good-contact weights and a common divisor
tuple envelope, the quantitative transfer is direct: a positive
occupation surplus cannot be hidden in a few denominator primes. -/
theorem weighted_divisor_contact_debt {J I H:Type*} [DecidableEq J] [DecidableEq I] [DecidableEq H]
    (S:Finset ℕ) (a M:ℕ) (C:Finset I) (p q x:I→ℕ) (K L:ℕ)
    (F:Finset H) (T:I→H→ℕ) (A:I→Finset J) (c:I→J→ℝ)
    (X r B:ℕ) (hr:0<r) (hL:0<L)
    (hT:∀ i∈C,∀ j∈F,0<T i j∧T i j≤X)
    (hB:(divisorEnvelopeConstant r*X)^F.card≤B^r)
    (hA:∀ i∈C,(A i).card≤∏ j∈F,(T i j).divisors.card)
    (hc:∀ i∈C,∀ j∈A i,|c i j|≤1)
    (hS:∀ d∈S,0<d∧d≤M) (hg:compactGapSafe S a M)
    (hcontact:∀ i∈C,(p i).Prime∧(q i).Prime∧
      L≤p i∧L≤q i∧poleBudget (M/p i)<p i∧poleBudget (M/q i)<q i∧
      a≤x i∧x i<M∧p i∣x i∧q i∣x i+1)
    (hp:∀ v:ℕ,(C.filter (fun i=>p i=v)).card≤K)
    (hq:∀ v:ℕ,(C.filter (fun i=>q i=v)).card≤K):
    ∃ E:Finset ℕ,(∀ v∈E,v.Prime∧L≤v∧v∣(gridMass S).den)∧
      (∑ i∈C,(∑ j∈A i,c i j)^2)≤((2*K*E.card:ℕ):ℝ)*(B:ℝ)^2 ∧
      L^E.card≤(gridMass S).den := by
  exact weighted_incidence_debt S a M C p q x K L
    (fun i=>(∑ j∈A i,c i j)^2) ((B:ℝ)^2) hL (by positivity)
    (fun i hi=>bounded_sieve_weight F (T i) (A i) (c i) X r B hr (hT i hi) hB (hA i hi) (hc i hi))
    hS hg hcontact hp hq
#print axioms peng26_weight_fraction
#print axioms weighted_divisor_contact_debt
end Erdos287.CompactPole
namespace Erdos287.CompactPole
open scoped BigOperators
/-- In an injective family of k linear form values, any chosen
contact endpoint has at most k preimages. The selector need not
be injective or fixed in advance. -/
theorem selected_form_fiber_bound {I F:Type*} [DecidableEq I] [DecidableEq F]
    (C:Finset I) (J:Finset F) (T:F→I→ℕ) (choose:I→F)
    (hchoose:∀ i∈C,choose i∈J)
    (hinj:∀ j∈J,Set.InjOn (T j) C) (v:ℕ):
    (C.filter (fun i=>T (choose i) i=v)).card≤J.card := by
  classical
  let V:=C.filter fun i=>T (choose i) i=v
  have hsub:V.image choose⊆J:=by
    intro j hj
    obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hj
    exact hchoose i (Finset.mem_filter.mp hi).1
  have hi:Set.InjOn choose V:=by
    intro i hi j hj he
    have hi':i∈V:=hi
    have hj':j∈V:=hj
    have hci:=Finset.mem_filter.mp hi'
    have hcj:=Finset.mem_filter.mp hj'
    have hh:T (choose i) i=T (choose i) j:=by simpa [he] using hci.2.trans hcj.2.symm
    exact hinj (choose i) (hchoose i hci.1) hci.1 hcj.1 hh
  have hh:=Finset.card_le_card hsub
  rwa [Finset.card_image_of_injOn hi] at hh
#print axioms selected_form_fiber_bound
end Erdos287.CompactPole
namespace Erdos287.CompactPole
/-- Positive integer affine forms have no collisions. Distinct
forms may coincide at particular parameters; the fiber lemma
already accounts for that multiplicity. -/
theorem positive_affine_form_injective (u v:ℕ) (hu:0<u):
    Function.Injective (fun n:ℕ=>u*n+v) := by
  intro i j h
  exact Nat.eq_of_mul_eq_mul_left hu (Nat.add_right_cancel h)
#print axioms positive_affine_form_injective
end Erdos287.CompactPole
