import XingSupplyLogScale
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 500000

/-- Choose the factor count logarithmically in the log-scale. If the
single alignment separation holds, no prime-count overhead hypothesis
remains. Both smoothness and count loss are stated explicitly. -/
theorem xing_log_scale_supply :
    ∃ J:ℕ,∀ z Z c X q:ℕ,0<z→q.Prime→3≤q→0<X→X≤Z→
      2^z≤Z→Z<2^(z+1)→Z≤2^c*(Z-X)→
      let r:=Nat.log 2 z+1
      (4*r+3)*max J (4*(r+c+12))≤4*z→
      ∃ j S, j≤z/r ∧
      2^(z-(j+(2*r+5)*r))≤(S:Finset ℕ).card ∧
      ∀ n∈S,0<n∧Odd n∧¬q∣n∧X≤n∧n≤Z∧
        (∀ p:ℕ,p.Prime→p∣n→n.factorization p≤1∧p≤2^(j+1)) := by
  obtain ⟨J,hJ⟩:=xing_supply_automatic_overhead
  refine ⟨J,?_⟩
  intro z Z c X q hz hq hq3 hX hXZ hzlo hzhi hw
  dsimp
  let r:=Nat.log 2 z+1
  intro hscale
  have hr:0<r:=by dsimp [r];omega
  obtain ⟨j,b,S,hjz,hlo,hhi,hb,hS,hprop⟩:=hJ z Z r c X q hr hq hq3 hX hXZ hzlo hzhi hw hscale (xing_log_scale_cost z c hz)
  have hbound:b≤2*r+5:=hb.trans (xing_log_scale_overhead z hz)
  have hjdiv:j≤z/r:=(Nat.le_div_iff_mul_le hr).mpr (by
    have hh:r*j≤z:=by omega
    simpa [mul_comm] using hh)
  have hle:z-(j+(2*r+5)*r)≤z-(j+b*r):=
    Nat.sub_le_sub_left (Nat.add_le_add_left (Nat.mul_le_mul_right r hbound) j) z
  exact ⟨j,S,hjdiv,(Nat.pow_le_pow_right (by decide) hle).trans hS,hprop⟩

#print axioms xing_log_scale_supply
end Erdos287
