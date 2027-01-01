import XingEnergyScaleParametersFull
open Filter
open scoped Topology BigOperators
namespace Erdos287

/-- At the full denominator scale the same smooth threshold supplies a
large surviving pool; this is what the low-frequency bound needs. -/
theorem xing_full_carrier_pool (D:ℕ) (hD:0<D) :
    ∀ᶠ h:ℕ in atTop,∀ y:ℕ,
      2*(3*h/(Nat.log 2 (3*h)+1)+1)≤y →
      2^(3*h-3*h/D)≤
        ((Finset.Icc (2^(3*h-1)) (2^(3*h))).filter
          fun n=>0<n∧n∣xingOddLCM (2^y)).card := by
  obtain ⟨N,hN⟩:=eventually_atTop.mp (xing_variable_carrier_multiplier D 1 hD)
  filter_upwards [eventually_ge_atTop (N+1)] with h hh
  intro y hy
  have h3:1≤3*h:=by omega
  have he:(2:ℕ)^(3*h)=2*2^(3*h-1):=by
    conv_lhs=>rw [show 3*h=3*h-1+1 by omega,pow_add,pow_one]
    ring
  obtain ⟨S,hcard,hS⟩:=hN (3*h) (by omega) (2^y) (2^(3*h)) (2^(3*h-1)) 3
    (by decide) (by decide) (by positivity) (Nat.pow_le_pow_right (by decide) (by omega))
    le_rfl (Nat.pow_lt_pow_right (by decide) (by omega))
    (by rw [he];norm_num;omega) (Nat.pow_le_pow_right (by decide) hy)
  apply hcard.trans (Finset.card_le_card ?_)
  intro n hn
  obtain ⟨hn0,hno,_,hnL,hnM,hprime⟩:=hS n hn
  refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hnL,hnM⟩,hn0,?_⟩
  apply xing_odd_lcm_divisible (2^y) n hn0 (Nat.odd_iff.mp hno)
  intro p hp
  by_cases hpn:p∣n
  · obtain ⟨hpow,hpY⟩:=hprime p hp hpn
    exact (Nat.pow_le_pow_right hp.pos hpow).trans (by simpa using hpY.trans' (Nat.le_self_pow (by decide : 2≠0) p))
  · have hf:n.factorization p=0:=by
      by_contra h
      exact hpn (Nat.dvd_of_factorization_pos h)
    rw [hf,pow_zero]
    exact Nat.one_le_pow _ _ (by decide)

#print axioms xing_full_carrier_pool
end Erdos287
