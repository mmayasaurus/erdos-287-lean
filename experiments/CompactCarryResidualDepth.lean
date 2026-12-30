import CompactFirstCarryFailure
open scoped BigOperators
namespace Erdos287
open CompactPole
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem first_carry_failure_valuation (p C:ℕ) (U:List ℕ) (f:ℕ) (hp:p.Prime)
    (h:firstCarryFailure p C U=some f):
    (C+layerValue p U).factorization p=f := by
  obtain ⟨hf,hd,hn⟩:=first_carry_failure_exact p C U f hp h
  have hN:C+layerValue p U≠0:=by intro hz;apply hn;rw [hz];exact dvd_zero _
  have h1: f≤(C+layerValue p U).factorization p:=(hp.pow_dvd_iff_le_factorization hN).mp hd
  have h2:¬f+1≤(C+layerValue p U).factorization p:=fun hh=>hn ((hp.pow_dvd_iff_le_factorization hN).mpr hh)
  omega

/-- Every first failed carry specifies the exact residual denominator
depth, provided the shared cofactor grid is p-free. -/
theorem first_carry_failure_residual (p C L:ℕ) (U:List ℕ) (f:ℕ) (hp:p.Prime)
    (hL:0<L) (hLp:¬p∣L) (h:firstCarryFailure p C U=some f):
    (((C+layerValue p U:ℕ):ℚ)/(p^U.length*L:ℕ)).den.factorization p=U.length-f := by
  obtain ⟨hf,hd,hn⟩:=first_carry_failure_exact p C U f hp h
  have hN:0<C+layerValue p U:=by
    by_contra! hh
    have hz:C+layerValue p U=0:=by omega
    exact hn (hz ▸ dvd_zero _)
  have hv:=first_carry_failure_valuation p C U f hp h
  have hLv:L.factorization p=0:=by
    by_contra! hh
    have hd:p^1∣L:=(hp.pow_dvd_iff_le_factorization hL.ne').mpr (by omega)
    exact hLp (by simpa using hd)
  rw [power_grid_den_factorization p U.length _ L hp hN hL,hLv,Nat.add_zero,hv]

theorem first_carry_success_clears (p C L:ℕ) (U:List ℕ) (hp:p.Prime)
    (hL:0<L) (hLp:¬p∣L) (h:firstCarryFailure p C U=none):
    ¬p∣(((C+layerValue p U:ℕ):ℚ)/(p^U.length*L:ℕ)).den := by
  obtain ⟨k,hk⟩:=first_carry_success_exact p C U hp h
  have he:((C+layerValue p U:ℕ):ℚ)/(p^U.length*L:ℕ)=(k:ℚ)/L:=by
    rw [hk];push_cast
    have hp0:(p:ℚ)≠0:=by exact_mod_cast hp.ne_zero
    have hl0:(L:ℚ)≠0:=by exact_mod_cast hL.ne'
    field_simp
  rw [he]
  have hD:((k:ℚ)/L).den∣L:=by
    have hh:=Rat.den_dvd (k:ℤ) (L:ℤ)
    exact (by simpa [Rat.divInt_eq_div] using Int.natCast_dvd_natCast.mp hh)
  exact fun hh=>hLp (hh.trans hD)

#print axioms first_carry_failure_residual
#print axioms first_carry_success_clears
end Erdos287
