import CofactorGridUpper
open Filter
open scoped BigOperators Topology
namespace Erdos287

/-- An ordinary tall prime row has no intrinsic denominator-grid
contraction at all under the raw large-layer condition. -/
theorem eventually_zero_row_grid_equal (t:ℕ) (ht:0<t) :
    ∀ᶠ k:ℕ in atTop,∀ M B:ℕ,M<2^(B+1)→B<t*(k+1)→
      ∀ p H:ℕ,p.Prime→p≤M→H<p→2^k≤H→
      ∀ J:Finset ℕ,(∀ j∈J,0<j ∧ j≤H)→H≤4*J.card→
      (∀ q:ℕ,q.Prime→q∣J.lcm id→8≤q^((J.lcm id).factorization q))→
      massDifferenceGrid (cofactorMenu J p 0) 0=J.lcm id := by
  filter_upwards [eventually_actual_lcm_divides_grid t ht] with k h
  intro M B hM hB p H hp hpM hpH hk J hJ hN hlarge
  letI:Fact p.Prime:=⟨hp⟩
  have hJ':∀ j∈J,0<j∧j<p:=fun j hj=>⟨(hJ j hj).1,(hJ j hj).2.trans_lt hpH⟩
  apply Nat.dvd_antisymm (cofactor_zero_grid_upper J p hJ')
  apply h M B hM hB p H hp.pos hpM hpH.le hk J _ hN hlarge 0 0
  intro j hj
  obtain ⟨h0,hH⟩:=hJ j hj
  exact ⟨h0,hH,(hp.coprime_iff_not_dvd.mpr (fun h=>not_le_of_gt (hH.trans_lt hpH) (Nat.le_of_dvd h0 h))).symm⟩

#print axioms eventually_zero_row_grid_equal
end Erdos287
