import XingCarrierNearest
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 500000

/-- A single missing power can be selected per base from a complete divisor cover. -/
theorem xing_missing_power_choice
    (P:Finset ℕ) (Q:ℕ) (h:ℤ) (m:ℕ)
    (hm:0<m) (hsmall:(m:ℤ)<2*h) (hlarge:2*h+(m:ℤ)<2*(Q:ℤ))
    (hcover:∀ v:ℕ,(∀ q∈P,q∣v)→Q∣v):
    ∃ q∈P,¬(q:ℤ)∣(m:ℤ)*xingNearest h m := by
  have hm':0<(m:ℤ):=by exact_mod_cast hm
  have H:=xing_nearest_half h m hm'
  have HL:=le_abs_self (h-(m:ℤ)*xingNearest h m)
  have HR:=neg_le_abs (h-(m:ℤ)*xingNearest h m)
  let v:ℤ:=(m:ℤ)*xingNearest h m
  have hv:0<v:=by dsimp [v]; linarith
  have hvQ:v<(Q:ℤ):=by dsimp [v]; linarith
  by_contra! hall
  have hnat:∀ q∈P,q∣v.toNat:=by
    intro q hq
    have hqv:=hall q hq
    change (q:ℤ)∣v at hqv
    have he:(v.toNat:ℤ)=v:=Int.toNat_of_nonneg hv.le
    rw [←he] at hqv
    exact_mod_cast hqv
  have hd:=hcover v.toNat hnat
  have hvn:0<v.toNat:=by omega
  have hle:=Nat.le_of_dvd hvn hd
  have hle':(Q:ℤ)≤v:=by
    have hh:(Q:ℤ)≤(v.toNat:ℤ):=by exact_mod_cast hle
    rwa [Int.toNat_of_nonneg hv.le] at hh
  omega

#print axioms xing_missing_power_choice
end Erdos287
