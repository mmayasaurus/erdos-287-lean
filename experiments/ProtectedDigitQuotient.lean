import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
open scoped BigOperators
namespace Erdos287
/-- For a carrier denominator q*c dividing the common denominator,
its normalized digit is a fixed unit times inverse cofactor. -/
theorem normalized_digit_inverse (p D q b c:ℕ) [NeZero p]
    (hq0:0<q) (hc:0<c) (hb:0<b) (hd:D=q*b) (hdiv:q*c∣D)
    (hu:(c:ZMod p)≠0) (hprime:p.Prime):
    (↑(D/(q*c):ℕ):ZMod p)=(b:ZMod p)*(c:ZMod p)⁻¹ := by
  letI : Fact p.Prime := ⟨hprime⟩
  have hmul:(D/(q*c))*(q*c)=D:=Nat.div_mul_cancel hdiv
  have hcancel:D/(q*c)*c=b:=by
    apply Nat.eq_of_mul_eq_mul_left hq0
    nlinarith
  have hcast:(↑(D/(q*c):ℕ):ZMod p)*(c:ZMod p)=b:=by rw [←Nat.cast_mul,hcancel]
  calc
    _=(↑(D/(q*c):ℕ):ZMod p)*((c:ZMod p)*(c:ZMod p)⁻¹):=by rw [mul_inv_cancel₀ hu,mul_one]
    _=_:=by rw [←mul_assoc,hcast]

/-- Multiplying all weights by one nonzero factor in a field
preserves complete subset-residue coverage. -/
theorem scaled_full_subset_coverage (p:ℕ) [Fact p.Prime]
    (J:Finset ℕ) (w:ℕ→ZMod p) (u:ZMod p) (hu:u≠0)
    (h:∀ t:ZMod p,∃ S⊆J,∑ d∈S,w d=t):
    ∀ t:ZMod p,∃ S⊆J,∑ d∈S,u*w d=t := by
  intro t
  obtain ⟨S,hS,hs⟩:=h (u⁻¹*t)
  refine ⟨S,hS,?_⟩
  rw [←Finset.mul_sum,hs,←mul_assoc,mul_inv_cancel₀ hu,one_mul]
#print axioms normalized_digit_inverse
#print axioms scaled_full_subset_coverage
end Erdos287
