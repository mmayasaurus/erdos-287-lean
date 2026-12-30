import CompactQuantitativeStrictPrimeClear
open scoped BigOperators
namespace Erdos287.FreeLayerLift
set_option maxHeartbeats 0

theorem near_noninteger_den_has_large_prime (r:ℚ) (H:ℕ) (h0:0<r) (h1:r<1)
    (hclear:∀ p:ℕ,p.Prime→p≤H→¬p∣r.den):
    ∃ q:ℕ,q.Prime∧H<q∧q∣r.den := by
  have hne:r.den≠1:=by
    intro he
    have hnum:=Rat.intCast_num_of_den_eq_one he
    have hp:(0:ℤ)<r.num:=by exact_mod_cast (show (0:ℚ)<r.num by rw [hnum];exact h0)
    have hlt:r.num<1:=by exact_mod_cast (show (r.num:ℚ)<1 by rw [hnum];exact h1)
    omega
  obtain ⟨p,hp,hd⟩:=Nat.exists_prime_and_dvd hne
  refine ⟨p,hp,?_,hd⟩
  by_contra! hn
  exact hclear p hp hn hd

theorem strict_clear_residual (r:ℚ) (H:ℕ) (hH:100≤H)
    (herr:0<1-r∧1-r≤3/((H:ℚ)+1))
    (hclear:∀ p:ℕ,p.Prime→p≤H→¬p∣r.den):
    ∃ q:ℕ,q.Prime∧H<q∧q∣r.den∧H<r.den := by
  have hHc:(100:ℚ)≤H:=by exact_mod_cast hH
  have hh:3/((H:ℚ)+1)<1:=by
    apply (div_lt_iff₀ (by positivity)).2
    linarith
  obtain ⟨q,hp,hq,hd⟩:=near_noninteger_den_has_large_prime r H (by linarith [herr.2]) (by linarith [herr.1]) hclear
  exact ⟨q,hp,hq,hd,hq.trans_le (Nat.le_of_dvd r.den_pos hd)⟩

#print axioms near_noninteger_den_has_large_prime
#print axioms strict_clear_residual
end Erdos287.FreeLayerLift
