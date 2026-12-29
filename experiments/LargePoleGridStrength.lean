import LargePoleGridExact
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem lp_all_sites_dvd : ∀ d∈lpA,d∣Nat.lcmUpto 800 := by
  intro d hd
  have hb:=Finset.mem_Icc.mp (lp_sub hd)
  have hd0 : 0 < d := by omega
  by_cases h:d ≤ 800
  · exact Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hd0,h⟩)
  · obtain ⟨hu,hv,huB,hvB,hcop,he⟩:=lp_factor_cert d (by omega) hb.2 hd
    have h1:lpFactor d∣Nat.lcmUpto 800:=Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hu,huB⟩)
    have h2:d/lpFactor d∣Nat.lcmUpto 800:=Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hv,hvB⟩)
    rw [←he]
    exact hcop.mul_dvd_of_dvd_of_dvd h1 h2
theorem lp_all_sites_smooth (d:ℕ) (hd:d∈lpA) : boundedPrimePowers d 800 := by
  intro p hp
  have h0:0<d:=by have h:=Finset.mem_Icc.mp (lp_sub hd);omega
  have hle:=((Nat.factorization_le_iff_dvd h0.ne' (Nat.lcmUpto_ne_zero 800)).2 (lp_all_sites_dvd d hd)) p
  rw [Nat.factorization_lcmUpto 800 hp] at hle
  exact (Nat.pow_le_pow_right hp.pos hle).trans (Nat.pow_log_le_self p (by decide))
theorem lp_exact_all_powers (t:ℕ) (ht:t≤21077) :
  ∃ S⊆lpA, compactGapSafe S 350 1600 ∧
    (∀ d∈S,boundedPrimePowers d 800) ∧
    (∑ d∈S,(1:ℚ)/d)=lpMass-t*(1/3326400:ℚ) := by
  obtain ⟨S,hS,hg,_,hs⟩:=lp_exact t ht
  exact ⟨S,hS,hg,fun d hd=>lp_all_sites_smooth d (hS hd),hs⟩
#print axioms lp_exact_all_powers
end Erdos287
