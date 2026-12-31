import XingCarrierFrequency
import XingCarrierToy
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 2000000

theorem xing_toy_cover (v:ℕ) (hv:∀ q∈xingToyP,q∣v):45045∣v := by
  have h9:=hv 9 (by decide)
  have h5:=hv 5 (by decide)
  have h7:=hv 7 (by decide)
  have h11:=hv 11 (by decide)
  have h13:=hv 13 (by decide)
  have h45:45∣v:=(show Nat.Coprime 9 5 by decide).mul_dvd_of_dvd_of_dvd h9 h5
  have h315:315∣v:=(show Nat.Coprime 45 7 by decide).mul_dvd_of_dvd_of_dvd h45 h7
  have h3465:3465∣v:=(show Nat.Coprime 315 11 by decide).mul_dvd_of_dvd_of_dvd h315 h11
  exact (show Nat.Coprime 3465 13 by decide).mul_dvd_of_dvd_of_dvd h3465 h13

theorem xing_toy_frequency (D:Finset ℕ) (h:ℤ) (hlo:20≤h) (hhi:h≤22522)
    (hk:D.card≤8):
    814651≤∑ n∈xingToyS\D,(2*(xingDist h n).toNat)^2*(45045/n)^2 := by
  have hm:∀ a∈xingToyA,0<a∧a≤39:=by decide +kernel
  have hcar:∀ a∈xingToyA,∀ q∈xingToyP,∀ n∈xingToyC a q,0<n∧a∣n∧q∣n:=by decide +kernel
  have H:=xing_frequency_budget xingToyA xingToyS D xingToyP xingToyC xingToyB
    xingToyEligible xingToyW 45045 1002001 8 h
    (by intro a ha; have H:=hm a ha; exact ⟨H.1,by omega,by omega⟩)
    xing_toy_cover
    (by intro a ha q hq; exact Finset.filter_subset _ _)
    xing_toy_rows
    (by intro a ha q hq n hn; exact (Finset.mem_filter.mp hn).2.1)
    xing_toy_prefix hcar hk
  rw [xing_toy_total] at H
  omega

#print axioms xing_toy_frequency
end Erdos287
