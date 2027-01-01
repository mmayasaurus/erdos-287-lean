import OAIExactRemainder
namespace Erdos287
set_option maxHeartbeats 500000

/-- Integer ceiling of Qt/u has the least nonnegative residue of -Qt. -/
def oaiCeiling (u Q t:ℕ):ℕ:=(Q*t+u-1)/u
def oaiRemainder (u Q t:ℕ):ℕ:=u*oaiCeiling u Q t-Q*t

theorem oai_remainder_range (u Q t:ℕ) (hu:0<u) (hQ:0<Q) (ht:0<t) :
    0<oaiCeiling u Q t ∧ oaiRemainder u Q t<u ∧
      u*oaiCeiling u Q t=Q*t+oaiRemainder u Q t := by
  unfold oaiRemainder oaiCeiling
  have hs:=Nat.mod_lt (Q*t+u-1) hu
  have he:=Nat.mod_add_div (Q*t+u-1) u
  have htq:0<Q*t:=mul_pos hQ ht
  have hz:0<(Q*t+u-1)/u:=Nat.div_pos (by omega) hu
  omega

/-- The exact numerator step is realizable without division assumptions
beyond the chosen divisor t. -/
theorem oai_remainder_step (u M Q t:ℕ)
    (hu:0<u) (hM:0<M) (hQ:0<Q) (ht:0<t) (htM:t∣M) :
    (u:ℚ)/(M*Q)=1/(((M/t:ℕ):ℚ)*oaiCeiling u Q t)+
      (oaiRemainder u Q t:ℚ)/(oaiCeiling u Q t*M*Q) ∧ oaiRemainder u Q t<u := by
  obtain ⟨hz,hr,he⟩:=oai_remainder_range u Q t hu hQ ht
  exact ⟨oai_remainder_identity u M Q t _ _ hu hM hQ ht hz htM he,hr⟩

#print axioms oai_remainder_range
#print axioms oai_remainder_step
end Erdos287
