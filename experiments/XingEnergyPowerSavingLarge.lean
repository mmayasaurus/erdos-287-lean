import XingGlobalEnergyActual
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 500000

/-- The combined pool count forces exponentially growing phase energy, even
after a power-sized arbitrary deletion. The dyadic parameters are explicit. -/
theorem xing_energy_power_saving_large (h y b:ℕ) (E:ℚ)
    (hh:32≤h) (hy:y≤h/16) (hb:b≤2^(5*h/2))
    (hc:(2:ℚ)^(2*h-2*h/32)*2^((h-y)-h/32)≤
      2^(h/16)*((b:ℚ)+(2:ℚ)^(2*h)*E)) :
    (2:ℚ)^(h/2)≤E := by
  have he:2*h-2*h/32+((h-y)-h/32) >
      h/16+2*h+h/2+1 := by omega
  have hbQ:(b:ℚ)≤(2:ℚ)^(5*h/2):=by exact_mod_cast hb
  by_contra! hn
  have hsmall:(2:ℚ)^(5*h/2)≤(2:ℚ)^(2*h+h/2):=
    pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) (by omega)
  have hpos:(0:ℚ)<2^(h/16):=by positivity
  have hr:2^(h/16)*((b:ℚ)+(2:ℚ)^(2*h)*E) <
      (2:ℚ)^(h/16+2*h+h/2+1) := by
    have hmul:=mul_lt_mul_of_pos_left hn (by positivity : (0:ℚ)<2^(2*h))
    rw [←pow_add] at hmul
    calc
      _ < (2:ℚ)^(h/16)*(2^(2*h+h/2)+2^(2*h+h/2)) :=
        mul_lt_mul_of_pos_left (add_lt_add_of_le_of_lt (hbQ.trans hsmall) hmul) hpos
      _ = _ := by simp only [pow_add,pow_one]; ring
  rw [←pow_add] at hc
  have hs:(2:ℚ)^(h/16+2*h+h/2+1) <
      (2:ℚ)^(2*h-2*h/32+((h-y)-h/32)) :=
    pow_lt_pow_right₀ (by norm_num : (1:ℚ)<2) he
  linarith

#print axioms xing_energy_power_saving_large
end Erdos287
