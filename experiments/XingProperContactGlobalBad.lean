import ProperPowerHeightBudget
import XingShortContactResidualJoin
open scoped BigOperators
namespace Erdos287
noncomputable section
open Classical

/-- Every proper-power short contact is charged to its base, exponent,
cofactor, and sign. Unlike the ordinary-prime case this global set
is small enough for the arbitrary-deletion allowance. -/
def xingProperContactBad (M J:ℕ):Finset ℕ :=
    (((Finset.Icc 2 M.sqrt) ×ˢ (Finset.Icc 2 (Nat.log 2 M))) ×ˢ (Finset.Icc 1 J)).biUnion
      (fun w=>({w.2*w.1.1^w.1.2-1,w.2*w.1.1^w.1.2+1}:Finset ℕ))

theorem xing_proper_contact_bad_card (M J:ℕ):
    (xingProperContactBad M J).card≤2*J*M.sqrt*Nat.log 2 M := by
  unfold xingProperContactBad
  calc
    _≤∑ w∈((Finset.Icc 2 M.sqrt) ×ˢ (Finset.Icc 2 (Nat.log 2 M))) ×ˢ (Finset.Icc 1 J),({w.2*w.1.1^w.1.2-1,w.2*w.1.1^w.1.2+1}:Finset ℕ).card:=Finset.card_biUnion_le
    _≤∑ _w∈((Finset.Icc 2 M.sqrt) ×ˢ (Finset.Icc 2 (Nat.log 2 M))) ×ˢ (Finset.Icc 1 J),2:=Finset.sum_le_sum (fun _ _=>(Finset.card_insert_le _ _).trans (by simp))
    _≤_:=by
      simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_product,Nat.card_Icc]
      have h1:M.sqrt+1-2≤M.sqrt:=by omega
      have h2:Nat.log 2 M+1-2≤Nat.log 2 M:=by omega
      have h3:J+1-1=J:=by omega
      rw [h3]
      exact (Nat.mul_le_mul_right 2 (Nat.mul_le_mul_right J (Nat.mul_le_mul h1 h2))).trans_eq (by ring)

theorem xing_proper_contact_bad_contains (M J n p e j:ℕ)
    (hp:2≤p) (he:2≤e) (hpow:p^e≤M) (hj:0<j) (hjJ:j≤J)
    (hcontact:n+1=j*p^e∨n-1=j*p^e) :n∈xingProperContactBad M J := by
  have hp2:p^2≤M:=(Nat.pow_le_pow_right (by omega) he).trans hpow
  have hpS:p≤M.sqrt:=Nat.le_sqrt.mpr (by simpa [pow_two] using hp2)
  have heL:e≤Nat.log 2 M:=Nat.le_log_of_pow_le (by decide : 1<2) ((Nat.pow_le_pow_left hp e).trans hpow)
  unfold xingProperContactBad
  apply Finset.mem_biUnion.mpr
  refine ⟨((p,e),j),Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hp,hpS⟩,Finset.mem_Icc.mpr ⟨he,heL⟩⟩,Finset.mem_Icc.mpr ⟨hj,hjJ⟩⟩,?_⟩
  have hpos:0<j*p^e:=mul_pos hj (pow_pos (by omega) _)
  rcases hcontact with h|h
  · have hn:n=j*p^e-1:=by omega
    simp [hn]
  · have hn:n=j*p^e+1:=by omega
    simp [hn]

#print axioms xing_proper_contact_bad_card
#print axioms xing_proper_contact_bad_contains
end
end Erdos287
