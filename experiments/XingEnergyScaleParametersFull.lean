import XingEnergyPowerSaving
open Filter
open scoped Topology BigOperators
namespace Erdos287
set_option maxHeartbeats 500000

/-- One common shrinking smooth threshold is sufficient for both pools. -/
theorem xing_energy_scale_parameters_full :
    ∀ᶠ h:ℕ in atTop,∃ y w:ℕ,
      y≤h/16 ∧ 0<w ∧ w≤Nat.log 2 (h-y)+1 ∧
      2*(h/w+1)≤y ∧ 2*(2*h/(Nat.log 2 (2*h)+1)+1)≤y ∧
      2*(3*h/(Nat.log 2 (3*h)+1)+1)≤y := by
  filter_upwards [eventually_ge_atTop (2^257:ℕ)] with h hh
  let w:=Nat.log 2 (h/2)+1
  let y:=8*(h/w+1)
  have hlarge:256≤h:=by omega
  have hw:0<w:=by dsimp [w];omega
  have hw256:256≤w:=by
    have hpow:(2:ℕ)^256≤h/2:=by
      norm_num at hh ⊢
      omega
    have hl:=Nat.le_log_of_pow_le (by decide : 1< (2:ℕ)) hpow
    dsimp [w];omega
  have hm:(h/w)*w≤h:=Nat.div_mul_le_self _ _
  have hmul:256*(h/w)≤h:=by
    have h0:=Nat.mul_le_mul_left (h/w) hw256
    exact (by simpa [mul_comm] using h0.trans hm)
  have hy:y≤h/16:=by dsimp [y];omega
  have hlow:h/2≤h-y:=by omega
  have hl:=Nat.log_mono_right (b:=2) hlow
  have hl2:Nat.log 2 (h/2)≤Nat.log 2 (2*h):=Nat.log_mono_right (by omega)
  let v:=Nat.log 2 (2*h)+1
  have hv:w≤v:=by dsimp [w,v];omega
  have hvp:0<v:=by omega
  have hmul2:(2*h/v)*w≤2*h:= (Nat.mul_le_mul_left _ hv).trans (Nat.div_mul_le_self _ _)
  have hdiv:2*h/v≤2*(h/w)+1:=by
    by_contra! hn
    have hs:(2*(h/w)+2)*w≤(2*h/v)*w:=Nat.mul_le_mul_right _ (by omega)
    have hlt:h%w<w:=Nat.mod_lt _ hw
    have he:=Nat.mod_add_div h w
    nlinarith
  let v3:=Nat.log 2 (3*h)+1
  have hv3:w≤v3:=by
    have hl3:=Nat.log_mono_right (b:=2) (show h/2≤3*h by omega)
    dsimp [w,v3];omega
  have hmul3:(3*h/v3)*w≤3*h:=(Nat.mul_le_mul_left _ hv3).trans (Nat.div_mul_le_self _ _)
  have hdiv3:3*h/v3≤3*(h/w)+2:=by
    by_contra! hn
    have hs:(3*(h/w)+3)*w≤(3*h/v3)*w:=Nat.mul_le_mul_right _ (by omega)
    have hlt:h%w<w:=Nat.mod_lt _ hw
    have he:=Nat.mod_add_div h w
    nlinarith
  refine ⟨y,w,hy,hw,by dsimp [w];omega, by dsimp [y];omega,?_,?_⟩
  · change 2*(2*h/v+1)≤y
    dsimp [y]
    omega
  · change 2*(3*h/v3+1)≤y
    dsimp [y]
    omega

#print axioms xing_energy_scale_parameters_full
end Erdos287
