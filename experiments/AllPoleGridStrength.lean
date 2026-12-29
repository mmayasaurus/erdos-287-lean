import AllPoleGridExact
import AllPoleGridBracketFixture
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem ap_all_sites_dvd : ∀ d∈apA,d∣Nat.lcmUpto 365 := by
  intro d hd
  have hb:=Finset.mem_Icc.mp (ap_sub hd)
  have hd0 : 0 < d := by omega
  by_cases h:d ≤ 365
  · exact Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hd0,h⟩)
  · obtain ⟨hu,hv,huB,hvB,hcop,he⟩:=ap_factor_cert d (by omega) hb.2 hd
    have h1:apFactor d∣Nat.lcmUpto 365:=Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hu,huB⟩)
    have h2:d/apFactor d∣Nat.lcmUpto 365:=Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hv,hvB⟩)
    rw [←he]
    exact hcop.mul_dvd_of_dvd_of_dvd h1 h2
theorem ap_all_sites_smooth (d:ℕ) (hd:d∈apA) : boundedPrimePowers d 365 := by
  intro p hp
  have h0:0<d:=by have h:=Finset.mem_Icc.mp (ap_sub hd);omega
  have hle:=((Nat.factorization_le_iff_dvd h0.ne' (Nat.lcmUpto_ne_zero 365)).2 (ap_all_sites_dvd d hd)) p
  rw [Nat.factorization_lcmUpto 365 hp] at hle
  exact (Nat.pow_le_pow_right hp.pos hle).trans (Nat.pow_log_le_self p (by decide))
theorem ap_exact_all_powers (t:ℕ) (ht:t≤182) :
  ∃ S⊆apA, compactGapSafe S 150 730 ∧
    (∀ d∈S,boundedPrimePowers d 365) ∧
    (∑ d∈S,(1:ℚ)/d)=apMass-t*(1/43680:ℚ) := by
  obtain ⟨S,hS,hg,_,hs⟩:=ap_exact t ht
  exact ⟨S,hS,hg,fun d hd=>ap_all_sites_smooth d (hS hd),hs⟩
#print axioms ap_exact_all_powers
end Erdos287
