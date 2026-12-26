import ActualShortPrimeRows
open scoped BigOperators
namespace Erdos287
/-- Proper prime powers below M can be covered by the images of
    pairs consisting of a base at most sqrt M and exponent at most log2 M. -/
theorem proper_power_card_budget (P:Finset ℕ) (M A B:ℕ)
    (hA:Nat.sqrt M≤A) (hB:Nat.log 2 M≤B)
    (hP:∀ d∈P,∃ p e:ℕ,2≤p ∧ 2≤e ∧ d=p^e ∧ d≤M) :
    P.card≤A*B := by
  classical
  let pairs := (Finset.Icc 1 A) ×ˢ (Finset.Icc 1 B)
  let im := pairs.image (fun x:ℕ×ℕ=>x.1^x.2)
  have hs : P⊆im := by
    intro d hd
    obtain ⟨p,e,hp,he,rfl,hm⟩ := hP d hd
    have hp2 : p^2≤M := (Nat.pow_le_pow_right (by omega) he).trans hm
    have hpA : p≤A := (Nat.le_sqrt.mpr (by simpa [pow_two] using hp2)).trans hA
    have heB : e≤B := (Nat.le_log_of_pow_le (by decide:1<2)
      ((Nat.pow_le_pow_left hp e).trans hm)).trans hB
    exact Finset.mem_image.mpr ⟨(p,e),Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega,hpA⟩,Finset.mem_Icc.mpr ⟨by omega,heB⟩⟩,rfl⟩
  calc
    _ ≤ im.card := Finset.card_le_card hs
    _≤pairs.card := Finset.card_image_le
    _=_ := by simp [pairs,Nat.card_Icc]

theorem proper_power_height_budget (P:Finset ℕ) (M A B T:ℕ)
    (hA:Nat.sqrt M≤A) (hB:Nat.log 2 M≤B)
    (hP:∀ d∈P,∃ p e:ℕ,2≤p ∧ 2≤e ∧ d=p^e ∧ d≤M)
    (hT:∀ d∈P,M/d≤T) :
    ∑ d∈P,M/d≤A*B*T := by
  calc
    _≤∑ _d∈P,T := Finset.sum_le_sum hT
    _=P.card*T := by simp
    _≤_ := Nat.mul_le_mul_right _ (proper_power_card_budget P M A B hA hB hP)
#print axioms proper_power_card_budget
#print axioms proper_power_height_budget
end Erdos287
