import LargeMixedPacketGeometry
import LargeMixedPacketHigh
import LargeMixedPacketMenus
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem lb_sub : lbA⊆Finset.Icc 200 1400 := Finset.sdiff_subset
theorem lb_site_bounds : ∀ d∈lbP,200 < d∧d < 1400∧d%2=0 := by decide +kernel
theorem lb_site_safe : ∀ d∈lbP,d∈safeEvenReserve lbP lbA 200 1400 := by
  intro d hd
  have ⟨hl,hu,hpar⟩:=lb_site_bounds d hd
  let H : Finset ℕ := {1201,1213,1217,1223,1229,1231,1237,1249,1259,1277,1279,1283,1289,1291,1297,1301,1303,1307,1319,1321,1327,1331,1361,1367,1369,1373,1381,1399}
  have hno : ∀ n∈H,1200 < n := by decide +kernel
  have hsmall : ∀ n∈lbP,n+1 ≤ 1200 := by decide +kernel
  have hsm:=hsmall d hd
  have hkeep : ∀ n,200 ≤ n→n ≤ 1200→n∈lbA := by
    intro n hn1 hn2
    change n∈Finset.Icc 200 1400\H
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨hn1,by omega⟩,fun hh=>by have :=hno n hh;omega⟩
  exact Finset.mem_filter.mpr ⟨hd,hl,hu,hkeep d (by omega) (by omega),
    hkeep (d-1) (by omega) (by omega),hkeep (d+1) (by omega) hsm⟩
theorem lb_packet_safe : ∀ z∈lbPairs.toFinset,lbU z∪lbV z⊆safeEvenReserve lbP lbA 200 1400 := by
  have h : ∀ z∈lbPairs.toFinset,lbU z∪lbV z⊆lbP := by decide +kernel
  intro z hz d hd
  exact lb_site_safe d (h z hz hd)
theorem lb_card : lbA.card=1173 := by
  let H : Finset ℕ := {1201,1213,1217,1223,1229,1231,1237,1249,1259,1277,1279,1283,1289,1291,1297,1301,1303,1307,1319,1321,1327,1331,1361,1367,1369,1373,1381,1399}
  have h : H⊆Finset.Icc 200 1400 := by
    intro d hd
    have h' : ∀ n∈H,200 ≤ n∧n ≤ 1400 := by decide +kernel
    exact Finset.mem_Icc.mpr (h' d hd)
  change (Finset.Icc 200 1400\H).card=1173
  rw [Finset.card_sdiff_of_subset h]
  have hc:H.card=28 := by decide +kernel
  rw [hc]
  simp
theorem lb_exact (t:ℕ) (ht:t  ≤  503954) :
    ∃ S⊆lbA,compactGapSafe S 200 1400∧
      (Nat.lcmUpto 1400/Nat.lcmUpto 1200∣∑ d∈S,Nat.lcmUpto 1400/d)∧
      S.card=1130∧
      (∑ d∈S,(1:ℚ)/d)=(∑ d∈lbA,(1:ℚ)/d)-(∑ z∈lbPairs.toFinset,∑ d∈lbU z,(1:ℚ)/d)-t*(1/43243200:ℚ) := by
  obtain ⟨S,hSA,hsg,hsp,hc,hm⟩:=protected_packet_radix_card lbA lbP lbPairs lbWeight lbU lbV (1/43243200) 1400 1200 200
    (by decide) (by decide) lb_sub lb_geometry (by decide +kernel)
    (by decide +kernel) lb_power lb_high lb_packet_safe lb_disjoint
    (by decide +kernel) lb_complete lb_weights lb_same_count t (by rw [lb_span];exact ht)
  have h1 : lbA.card=1173 := lb_card
  have h2 : (∑ z∈lbPairs.toFinset,(lbU z).card)=43 := by decide +kernel
  rw [h1,h2] at hc
  exact ⟨S,hSA,hsg,hsp,by omega,hm⟩

#print axioms lb_exact
end Erdos287
