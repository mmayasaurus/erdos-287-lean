import XingCarrierPin
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 0

/-- A telescoping charge for selected increasing base sizes. -/
def carrierCharge (prev:ℕ) (xs:List ℕ) (active:ℕ→Bool):ℕ :=
  match xs with
  | [] => 0
  | x::ys => (if active x then x^2-prev^2 else 0)+carrierCharge x ys active

theorem carrier_charge_bound (prev B:ℕ) (xs:List ℕ) (active:ℕ→Bool)
    (ho:xs.Pairwise (·≤·)) (hp:∀ x∈xs,prev≤x)
    (hB:∀ x∈xs,active x=true→x≤B):
    carrierCharge prev xs active≤B^2-prev^2 := by
  induction xs generalizing prev with
  | nil => simp [carrierCharge]
  | cons x xs ih =>
    have hx:prev≤x:=hp x (by simp)
    have ht:=ih x (List.pairwise_cons.mp ho).2 (List.pairwise_cons.mp ho).1
      (fun y hy=>hB y (by simp [hy]))
    by_cases ha:active x=true
    · have hb:=hB x (by simp) ha
      have h1:prev^2≤x^2:=Nat.pow_le_pow_left hx _
      have h2:x^2≤B^2:=Nat.pow_le_pow_left hb _
      simp [carrierCharge,ha]
      omega
    · have h1:prev^2≤x^2:=Nat.pow_le_pow_left hx _
      simp [carrierCharge,ha]
      omega

#print axioms carrier_charge_bound
end Erdos287
