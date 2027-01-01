import XingSignedGridCore
open scoped BigOperators
namespace Erdos287
open Classical
noncomputable section

/-- A divisor larger than a local modification's span has at most
one carrier, regardless of the signs of its reciprocal changes. -/
theorem xing_short_divisor_unique (q n m L:ℕ)
    (hq:L<q) (hspan:n≤m+L∧m≤n+L) (hn:q∣n) (hm:q∣m):n=m:=by
  obtain ⟨i,hi⟩:=hn
  obtain ⟨j,hj⟩:=hm
  by_contra h
  have hij:i≠j:=fun he=>h (by rw [hi,hj,he])
  rcases lt_or_gt_of_ne hij with hlt|hlt
  · have hstep:=Nat.mul_le_mul_left q (show i+1 ≤ j by omega)
    rw [Nat.mul_add,Nat.mul_one] at hstep
    omega
  · have hstep:=Nat.mul_le_mul_left q (show j+1 ≤ i by omega)
    rw [Nat.mul_add,Nat.mul_one] at hstep
    omega

/-- A short exact correction on a grid must avoid every changed
denominator divisible by a prime power larger than the span when
that power is absent from the target grid. -/
theorem xing_short_exchange_no_large_power (S:Finset ℕ) (a L K p e n:ℕ)
    (hp:p.Prime) (he:0<e) (hspan:L<p^e) (hK:¬p^e∣K)
    (hS:∀ m∈S,0<m∧a≤m∧m≤a+L) (hd:p^e∣n)
    (pos:ℕ→Bool) (hgrid:(xingSignedGridMass S pos).den∣K):
    n∉S := by
  intro hn
  have hu:∀ m∈S,m≠n→¬p^e∣m:=by
    intro m hm hne hdm
    exact hne (xing_short_divisor_unique (p^e) m n L hspan
      ⟨by have :=(hS m hm).2.2;have :=(hS n hn).2.1;omega,
       by have :=(hS n hn).2.2;have :=(hS m hm).2.1;omega⟩ hdm hd)
  exact hK ((xing_signed_unique_power_survives S pos n p e hp he hn (fun m hm=>(hS m hm).1) hd hu).trans hgrid)

/-- In particular, if a short interval contains many denominators
with a prime factor exceeding its span and the grid cutoff, all of
those denominators are frozen in every grid-preserving exchange.
The supply of large factors is a separate analytic hypothesis. -/
theorem xing_short_exchange_frozen_count (S U F:Finset ℕ) (a L K Y:ℕ)
    (hS:S⊆U) (hU:∀ n∈U,0<n∧a≤n∧n≤a+L)
    (hF:F⊆U) (hKY:∀ p:ℕ,p.Prime→Y<p→¬p∣K)
    (hFactor:∀ n∈F,∃ p:ℕ,p.Prime∧L<p∧Y<p∧p∣n)
    (pos:ℕ→Bool) (hgrid:(xingSignedGridMass S pos).den∣K):
    S.card+F.card≤U.card := by
  have hdis:Disjoint S F:=Finset.disjoint_left.mpr (by
    intro n hn hf
    obtain ⟨p,hp,hL,hY,hd⟩:=hFactor n hf
    have hnot:=xing_short_exchange_no_large_power S a L K p 1 n hp (by decide)
      (by simpa using hL) (by simpa using hKY p hp hY)
      (fun n hn=>hU n (hS hn)) (by simpa using hd) pos hgrid
    exact hnot hn)
  rw [←Finset.card_union_of_disjoint hdis]
  exact Finset.card_le_card (Finset.union_subset hS hF)

#print axioms xing_short_divisor_unique
#print axioms xing_short_exchange_no_large_power
#print axioms xing_short_exchange_frozen_count
end
end Erdos287
