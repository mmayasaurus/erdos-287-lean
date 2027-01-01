import XingTwoPowerFactorBound
open Filter
open scoped Topology BigOperators
namespace Erdos287
set_option maxHeartbeats 500000

/-- The original carrier multiplier interval is obtained by integer
division by the extra prime power. Its relative width and binary
scale are retained explicitly. -/
theorem xing_carrier_range_transfer (L M m p e H:ℕ)
    (hm:0<m) (hp:p.Prime) (hL:0<L) (hLM:L≤M)
    (hH:m*H≤M) :
    let a:=p^(e-m.factorization p)
    let u:=(L+m*a-1)/(m*a)
    let v:=H/a
    ∀ d∈Finset.Icc u v,0<d ∧ d*a≤H ∧ L≤m*d*a ∧ m*d*a≤M := by
  dsimp
  let a:=p^(e-m.factorization p)
  have ha:0<a:=pow_pos hp.pos _
  have hma:0<m*a:=mul_pos hm ha
  let u:=(L+m*a-1)/(m*a)
  have hu:0<u:=Nat.div_pos (by omega) hma
  have hceil:L≤m*a*u:=by
    have hs:=Nat.mod_lt (L+m*a-1) hma
    have he:=Nat.mod_add_div (L+m*a-1) (m*a)
    change (L+m*a-1)%(m*a)+(m*a)*u=L+m*a-1 at he
    omega
  intro d hd
  change d∈Finset.Icc u (H/a) at hd
  obtain ⟨hdu,hdv⟩:=Finset.mem_Icc.mp hd
  have hda:d*a≤H:=(Nat.mul_le_mul_right a hdv).trans (Nat.div_mul_le_self _ _)
  have hloc:L≤m*a*d:=hceil.trans (Nat.mul_le_mul_left _ hdu)
  have hhigh:m*(d*a)≤M:=(Nat.mul_le_mul_left m hda).trans hH
  exact ⟨hu.trans_le hdu,hda,by simpa [mul_assoc,mul_comm,mul_left_comm] using hloc,
    by simpa [mul_assoc] using hhigh⟩

#print axioms xing_carrier_range_transfer
end Erdos287
