import CompactPrimeDyadicExceptAnchors
import CompactAdaptedAnchorGeometry
open scoped BigOperators
namespace Erdos287.FreeLayerLift
set_option maxHeartbeats 0
/-- The trim exponent can also be chosen to exceed an independent
odd-row valuation bound, at a cost linear in H and exponential only
in the valuation bound. -/
theorem dyadic_prime_trim_cap (A B E H V:ℕ) (hH:3≤H) (hA:0<A)
    (hB:2^E≤B) (hB':B<2^(E+1)) (hEV:V+4≤E) (hH':8*H≤B) (hBig:4*H*2^(V+3)≤B) (hEV':2*V+6≤E):
    ∃ J:ℕ,0<J∧J≤E∧4*H*2^J≤B∧V<J+1∧3≤J+1 ∧
      (dyadicTrim A B E (E-J)).card≤max (8*H) (2^(V+3)) := by
  let J0:=Nat.log 2 (B/(4*H))
  let J:=min J0 (E-(V+3))
  have hQ:2≤B/(4*H):=(Nat.le_div_iff_mul_le (by omega:0<4*H)).mpr (by omega)
  have hJ0:0<J0:=Nat.log_pos (by decide:1<2) hQ
  have hJ0pow:2^J0≤B/(4*H):=Nat.pow_log_le_self _ (by omega)
  have hJ0':J0≤E:=by
    apply Nat.le_of_not_gt
    intro h
    have hh:2^(E+1)≤2^J0:=Nat.pow_le_pow_right (by decide) (by omega)
    have hh':B/(4*H)≤B:=Nat.div_le_self _ _
    omega
  have hJ:0<J:=by dsimp [J];omega
  have hJE:J≤E:=by dsimp [J];omega
  have hfit:4*H*2^J≤B:=by
    have h1:2^J≤2^J0:=Nat.pow_le_pow_right (by decide:0<2) (by dsimp [J];omega)
    have h2:2^J0*(4*H)≤B:=(Nat.le_div_iff_mul_le (by omega:0<4*H)).mp hJ0pow
    exact (Nat.mul_le_mul_left _ h1).trans (by simpa [Nat.mul_comm] using h2)
  have hpow:2^E=2^J0*2^(E-J0):=by rw [←pow_add,Nat.add_sub_of_le hJ0']
  have hhi:B/(4*H)<2^(J0+1):=Nat.lt_pow_succ_log_self (by decide:1<2) _
  have hbig:B<4*H*2^(J0+1):=by
    exact (Nat.div_lt_iff_lt_mul (by omega:0<4*H)).mp hhi |>.trans_eq (Nat.mul_comm _ _)
  have h2R:2^(E-J0)≤8*H:=by
    rw [pow_succ] at hbig
    rw [hpow] at hB
    by_contra! h
    have hh:=Nat.mul_lt_mul_of_pos_left h (show 0<2^J0 by positivity)
    nlinarith
  have hR:2^(E-J)≤max (8*H) (2^(V+3)):=by
    by_cases h:J0≤E-(V+3)
    · have he:J=J0:=min_eq_left h
      rw [he]
      exact h2R.trans (le_max_left _ _)
    · have he:J=E-(V+3):=min_eq_right (by omega)
      rw [he,show E-(E-(V+3))=V+3 by omega]
      exact le_max_right _ _
  have hjbig:V+3≤J0:=Nat.le_log_of_pow_le (by decide:1<2) ((Nat.le_div_iff_mul_le (by omega:0<4*H)).mpr (by simpa [Nat.mul_comm] using hBig))
  refine ⟨J,hJ,hJE,hfit,?_,?_,(dyadic_trim_card A B E (E-J) hA hB' (by omega)).trans hR⟩ <;> dsimp [J] <;> omega

#print axioms dyadic_prime_trim_cap
end Erdos287.FreeLayerLift
