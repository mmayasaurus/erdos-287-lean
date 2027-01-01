import ChenResidualPropagation
open scoped BigOperators
namespace Erdos287
open Classical
noncomputable section
/-- A single-site exact grid test cannot distinguish any free site
if each free denominator divides the LCM of the other free sites.
The condition is stronger than local grid compatibility and
identifies precisely why repeated highest prime-power carriers
can defeat this propagation mechanism. -/
theorem residual_single_site_grid_barrier (V D:Finset ℕ) (z:ℚ) (n:ℕ)
    (hD:D⊆V) (hn:n∈V\D) (hn0:0<n)
    (hz:residualGridAllowed V D z)
    (hrep:n∣((V\D).erase n).lcm id):
    residualGridAllowed (V.erase n) D z ∧ residualGridAllowed V (insert n D) z := by
  let R:=V\D
  let L:=(R.erase n).lcm id
  have he:R.lcm id=L:=by
    apply Nat.dvd_antisymm
    · apply Finset.lcm_dvd
      intro k hk
      by_cases h:k=n
      · simpa [h,L,R] using hrep
      · exact Finset.dvd_lcm (Finset.mem_erase.mpr ⟨h,hk⟩)
    · exact Finset.lcm_dvd (fun k hk=>Finset.dvd_lcm (Finset.mem_of_mem_erase hk))
  have hv:(V.erase n)\D=R.erase n:=by
    ext k
    simp [R,Finset.mem_erase,Finset.mem_sdiff]
    tauto
  have hi:V\insert n D=R.erase n:=by
    ext k
    simp [R,Finset.mem_erase,Finset.mem_sdiff]
    tauto
  have hzd:(z-∑ k∈D,(1:ℚ)/k).den∣L:=by
    change (z-∑ k∈D,(1:ℚ)/k).den∣R.lcm id at hz
    rwa [he] at hz
  constructor
  · exact (by unfold residualGridAllowed;rw [hv];exact hzd)
  · unfold residualGridAllowed
    rw [hi,Finset.sum_insert (Finset.mem_sdiff.mp hn).2]
    have hq:((1:ℚ)/n).den∣L:=by rw [one_div,Rat.inv_natCast_den_of_pos hn0];exact hrep
    have hsub:=Rat.sub_den_dvd_lcm (z-∑ k∈D,(1:ℚ)/k) ((1:ℚ)/n)
    rw [show z-((1:ℚ)/n+∑ k∈D,(1:ℚ)/k)=(z-∑ k∈D,(1:ℚ)/k)-(1:ℚ)/n by ring]
    exact hsub.trans (Nat.lcm_dvd hzd hq)

#print axioms residual_single_site_grid_barrier
end
end Erdos287
