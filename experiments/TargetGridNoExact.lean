import TargetGridBaselinePole
import TargetGridBracketFixture
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 500000
set_option maxRecDepth 100000

theorem tg_off_grid (t:ℕ) : tgMass-t*(1/21621600:ℚ)≠1 := by
  intro ht
  let L:=Nat.lcmUpto 730
  have hS : ∀ n∈tgBase,0 < n∧n ≤ 730 := by
    intro n hn
    have h: n∈Finset.Icc 150 730:=(Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hn).1).1
    exact ⟨by have := (Finset.mem_Icc.mp h).1;omega,(Finset.mem_Icc.mp h).2⟩
  have hL : 0 < L:=Nat.lcmUpto_pos _
  -- use explicit cleared numerator, rather than arbitrary integer witness
  let N:=∑ n∈tgBase,L/n
  have he:tgMass=(N:ℚ)/L:=by
    dsimp [tgMass,N]
    push_cast
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro n hn
    have hd:n∣L:=Finset.dvd_lcm (Finset.mem_Icc.mpr (hS n hn))
    have h:((L/n:ℕ):ℚ)*n=L:=by exact_mod_cast Nat.div_mul_cancel hd
    have hn0:0 < (n:ℚ):=by exact_mod_cast (hS n hn).1
    have hL0:0 < (L:ℚ):=by exact_mod_cast hL
    field_simp
    linarith
  rw [he] at ht
  have hLR : (L:ℚ)≠0:=by exact_mod_cast hL.ne'
  have eq:(21621600:ℚ)*N=(21621600+t)*L:=by
    field_simp at ht
    nlinarith only [ht]
  have eqN:21621600*N=(21621600+t)*L:=by exact_mod_cast eq
  have hp:367∣L:=Finset.dvd_lcm (Finset.mem_Icc.mpr (by decide))
  have hh:367∣21621600*N:=by rw [eqN]; exact dvd_mul_of_dvd_right hp _
  have hh' : 367∣N:=(show Nat.Coprime 367 21621600 by decide).dvd_of_dvd_mul_left hh
  exact tg_base_lcm_pole hh'

#print axioms tg_off_grid
end Erdos287
