import XingVariableCarrierUniform
open Filter
open scoped Topology BigOperators
namespace Erdos287
set_option maxHeartbeats 500000

/-- Passing to the multiplier interval loses at most two sites, with
an explicit width budget inherited from the original interval. -/
theorem xing_quotient_width (L m H a C:ℕ)
    (hm:0<m) (ha:0<a) (hL:0<L) (hLM:L≤m*H) (hC:0<C)
    (hwidth:m*H≤C*(m*H-L)) :
    let u:=(L+m*a-1)/(m*a)
    let v:=H/a
    v≤C*(v-u+2) := by
  dsimp
  have hmA:0<m*a:=mul_pos hm ha
  have h:= (xing_cofactor_placement L (m*H) (m*a) hmA hL hLM).2.2
  have hv:(m*H)/(m*a)=H/a:=Nat.mul_div_mul_left H a hm
  rw [hv] at h
  have hh : m*H≤C*(m*a*(H/a-(L+m*a-1)/(m*a)+2)):=
    hwidth.trans (Nat.mul_le_mul_left _ h)
  have hmul : (m*a)*(H/a)≤m*H:=by
    have hda:a*(H/a)≤H:=Nat.mul_div_le _ _
    calc
      _=m*(a*(H/a)):=by ring
      _≤_:=Nat.mul_le_mul_left _ hda
  have hcancel:(m*a)*(H/a)≤(m*a)*(C*(H/a-(L+m*a-1)/(m*a)+2)):=by
    exact hmul.trans (hh.trans_eq (by ring))
  exact Nat.le_of_mul_le_mul_left hcancel hmA

/-- When the quotient is large compared with the width factor, the
rounding loss disappears into a factor-two enlargement. -/
theorem xing_quotient_width_absorb (u v C:ℕ)
    (hC:0<C) (hwidth:v≤C*(v-u+2)) (hlarge:4*C≤v):
    u≤v ∧ v≤2*C*(v-u) := by
  have h1:C*(v-u+2)=C*(v-u)+2*C:=by ring
  rw [h1] at hwidth
  have hpos:0<v-u:=by
    by_contra! h
    have h0:v-u=0:=by omega
    rw [h0,mul_zero,zero_add] at hwidth
    omega
  refine ⟨by omega,?_⟩
  change v≤2*C*(v-u)
  have hh : 2*C*(v-u)=2*(C*(v-u)):=by ring
  rw [hh]
  omega

#print axioms xing_quotient_width
#print axioms xing_quotient_width_absorb
end Erdos287
