import ActualZeroRowSaturation
open Filter
open scoped BigOperators Topology
namespace Erdos287

/-- A terminal interval of length at least half the height contains
a multiple of every positive integer at most the height. -/
theorem terminal_half_multiple (a H d:ℕ) (hd:0<d) (hdH:d≤H) (ha:2*a≤H+1):
    ∃ j∈Finset.Icc a H, d∣j := by
  by_cases he:d≥a
  · exact ⟨d,Finset.mem_Icc.mpr ⟨he,hdH⟩,dvd_rfl⟩
  · let j:=((a+d-1)/d)*d
    have hj:a≤j:=by
      have hm:=Nat.mod_lt (a+d-1) hd
      have heq:=Nat.mod_add_div (a+d-1) d
      dsimp [j]
      rw [Nat.mul_comm d] at heq
      omega
    have hjH:j≤H:=by
      have hh:=Nat.div_mul_le_self (a+d-1) d
      dsimp [j] at *
      omega
    exact ⟨j,Finset.mem_Icc.mpr ⟨hj,hjH⟩,dvd_mul_left _ _⟩

theorem terminal_half_lcm (a H:ℕ) (ha:0<a) (hh:2*a≤H+1):
    (Finset.Icc a H).lcm id=Nat.lcmUpto H := by
  apply Nat.dvd_antisymm
  · apply Finset.lcm_dvd
    intro j hj
    have h:=Finset.mem_Icc.mp hj
    exact Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨by omega,h.2⟩)
  · apply Finset.lcm_dvd
    intro d hd
    obtain ⟨h0,hH⟩:=Finset.mem_Icc.mp hd
    obtain ⟨j,hj,hdiv⟩:=terminal_half_multiple a H d h0 hH hh
    exact hdiv.trans (Finset.dvd_lcm hj)

theorem terminal_large_layers (a H:ℕ) (ha:0<a) (hh:2*a≤H+1) (hH:343≤H):
    ∀ q:ℕ,q.Prime→q∣(Finset.Icc a H).lcm id→8≤q^(((Finset.Icc a H).lcm id).factorization q) := by
  rw [terminal_half_lcm a H ha hh]
  intro q hq hdiv
  have hC:0<Nat.lcmUpto H:=Nat.lcmUpto_pos H
  by_cases hq8:8≤q
  · have h1:1≤(Nat.lcmUpto H).factorization q:=by
      apply (hq.pow_dvd_iff_le_factorization hC.ne').mp
      simpa using hdiv
    have hqle:q^1≤q^(Nat.lcmUpto H).factorization q:=Nat.pow_le_pow_right hq.pos h1
    simpa using hq8.trans (by simpa only [pow_one] using hqle : q≤q^(Nat.lcmUpto H).factorization q)
  · have h3:q^3≤H:=by
      have hle:q≤7:=by omega
      exact (Nat.pow_le_pow_left hle 3).trans (by norm_num;omega)
    have hd:q^3∣Nat.lcmUpto H:=Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨Nat.pow_pos hq.pos, h3⟩)
    have hfac:3≤(Nat.lcmUpto H).factorization q:=(hq.pow_dvd_iff_le_factorization hC.ne').mp hd
    calc
      8=2^3:=rfl
      _≤q^3:=Nat.pow_le_pow_left hq.two_le 3
      _≤q^(Nat.lcmUpto H).factorization q:=Nat.pow_le_pow_right hq.pos hfac

theorem eventually_terminal_grid_saturation (t:ℕ) (ht:0<t) :
    ∀ᶠ k:ℕ in atTop,∀ M B:ℕ,M<2^(B+1)→B<t*(k+1)→
      ∀ p H:ℕ,p.Prime→p≤M→H<p→2^k≤H→343≤H→
      ∀ a:ℕ,0<a→2*a≤H+1→
      massDifferenceGrid (cofactorMenu (Finset.Icc a H) p 0) 0=Nat.lcmUpto H := by
  filter_upwards [eventually_zero_row_grid_equal t ht] with k h
  intro M B hM hB p H hp hpM hpH hk hH a ha hh
  rw [←terminal_half_lcm a H ha hh]
  apply h M B hM hB p H hp hpM hpH hk (Finset.Icc a H)
  · intro j hj
    have h:=Finset.mem_Icc.mp hj
    omega
  · rw [Nat.card_Icc]
    omega
  · exact terminal_large_layers a H ha hh hH

#print axioms terminal_half_lcm
#print axioms terminal_large_layers
#print axioms eventually_terminal_grid_saturation
end Erdos287
