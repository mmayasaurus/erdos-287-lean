import XingOddComplementValuation
namespace Erdos287

/-- A fixed-power cutoff repair only reduces the residual to lcmUpto B.
The remaining quotient from B down to the tiny smooth cutoff is exact. -/
theorem xing_complement_factor (Y B M:ℕ) (hY:Y≤B) (hB:B≤M):
    Nat.lcmUpto M/xingOddLCM Y=
      (Nat.lcmUpto M/Nat.lcmUpto B)*(Nat.lcmUpto B/xingOddLCM Y) := by
  let Q:=xingOddLCM Y
  let X:=Nat.lcmUpto B
  let D:=Nat.lcmUpto M
  have hQ:0<Q:=xing_odd_lcm_pos _
  have hx:Q∣X:=xing_odd_lcm_dvd_full Y B hY
  have hd:X∣D:=Nat.lcmUpto_dvd_lcmUpto hB
  have h1:(D/X)*X=D:=Nat.div_mul_cancel hd
  have h2:(X/Q)*Q=X:=Nat.div_mul_cancel hx
  have h3:(D/Q)*Q=D:=Nat.div_mul_cancel (hx.trans hd)
  change D/Q=(D/X)*(X/Q)
  apply Nat.eq_of_mul_eq_mul_right hQ
  rw [h3,mul_assoc,h2,h1]

/-- Once the high phase passes, check the reduced numerator against
the remaining cutoff quotient rather than recomputing every row. -/
theorem xing_remaining_quotient_iff (Y B M N:ℕ) (hY:Y≤B) (hB:B≤M)
    (hpass:Nat.lcmUpto M/Nat.lcmUpto B∣N):
    Nat.lcmUpto M/xingOddLCM Y∣N ↔
      Nat.lcmUpto B/xingOddLCM Y∣N/(Nat.lcmUpto M/Nat.lcmUpto B) := by
  rw [xing_complement_factor Y B M hY hB]
  let C:=Nat.lcmUpto M/Nat.lcmUpto B
  let D:=Nat.lcmUpto B/xingOddLCM Y
  have hC:0<C:=threshold_lcm_divisor_pos M B hB
  have hN:C*(N/C)=N:=Nat.mul_div_cancel' hpass
  change C*D∣N ↔ D∣N/C
  constructor
  · rintro ⟨n,hn⟩
    refine ⟨n,?_⟩
    apply Nat.eq_of_mul_eq_mul_left hC
    rw [hN,hn,mul_assoc]
  · rintro ⟨n,hn⟩
    refine ⟨n,?_⟩
    rw [←hN,hn,mul_assoc]

#print axioms xing_complement_factor
#print axioms xing_remaining_quotient_iff
end Erdos287
