import ChenResidualMissingPrime
open scoped BigOperators
namespace Erdos287
open Classical
noncomputable section
/-- A unique carrier of a required residual prime power is
mandatory, not just an available site. The rule works with
arbitrary already-forced and forbidden assignments. -/
theorem residual_unique_carrier_forced (R S:Finset ℕ) (z:ℚ) (p e n:ℕ)
    (hS:S⊆R) (hR:∀ m∈R,0<m) (hs:∑ m∈S,(1:ℚ)/m=z)
    (hp:p.Prime) (he:0<e) (hneed:p^e∣z.den)
    (huniq:∀ m∈R,p^e∣m→m=n):n∈S := by
  have hden:z.den∣S.lcm id:=by
    rw [←hs]
    apply CompactPole.sum_den_dvd_common
    intro m hm
    rw [one_div,Rat.inv_natCast_den_of_pos (hR m (hS hm))]
    exact Finset.dvd_lcm hm
  obtain ⟨m,hm,hd⟩:=CompactPole.prime_power_lcm_carrier S p e hp he
    (fun m hm=>hR m (hS hm)) (hneed.trans hden)
  rwa [huniq m (hS hm) hd] at hm

theorem demanded_unique_carrier_forced (V D S:Finset ℕ) (z:ℚ) (p e n:ℕ)
    (hS:S⊆V) (hV:∀ m∈V,0<m) (hD:D⊆S) (hs:∑ m∈S,(1:ℚ)/m=z)
    (hp:p.Prime) (he:0<e) (hneed:p^e∣(z-∑ m∈D,(1:ℚ)/m).den)
    (huniq:∀ m∈V\D,p^e∣m→m=n):n∈S\D := by
  have h:=Finset.sum_sdiff (f:=fun m:ℕ=>(1:ℚ)/m) hD
  have hsub:S\D⊆V\D:=by
    intro m hm
    obtain ⟨hm,hnd⟩:=Finset.mem_sdiff.mp hm
    exact Finset.mem_sdiff.mpr ⟨hS hm,hnd⟩
  exact residual_unique_carrier_forced (V\D) (S\D) (z-∑ m∈D,(1:ℚ)/m) p e n
    hsub (fun _ hm=>hV _ (Finset.mem_sdiff.mp hm).1) (by linarith) hp he hneed huniq

#print axioms residual_unique_carrier_forced
#print axioms demanded_unique_carrier_forced
end
end Erdos287
