import CompactExpandedBandMenus
open scoped BigOperators
namespace Erdos287.FreeLayerLift.Expanded
set_option maxHeartbeats 0
set_option maxRecDepth 100000

noncomputable def boundedLayer (p e i:ℕ) : Finset ℕ :=
  (bandK p (i+1)).image (fun k=>p^(e-i)*k)

theorem bounded_layer_geometry (B p e i:ℕ) (hp:p∈evenBasePrimes) (hi:i<e)
    (hlo: 90*p^(e+1)<100*B) (hhi:B<p^(e+1)) (hB:1000≤B)
    (d:ℕ) (hd:d∈boundedLayer p e i) :
    (B+4)/5<d ∧ d<B ∧ Even d ∧
    (∀ q∈evenBasePrimes, q≠p → ¬q∣d) := by
  obtain ⟨k,hk,rfl⟩:=Finset.mem_image.mp hd
  obtain ⟨hev,hklo,hkhi,hcop⟩:=(bandK_props p (i+1) hp (by omega)).2 k hk
  have hp':=evenBasePrime p hp
  have he : e-i+(i+1)=e+1 := by omega
  have hprod:p^(e-i)*p^(i+1)=p^(e+1):=by rw [←pow_add,he]
  have hl:=Nat.mul_le_mul_left (p^(e-i)) hklo
  have hu:=Nat.mul_le_mul_left (p^(e-i)) hkhi
  have ll : 21*p^(e+1)≤100*(p^(e-i)*k) := by nlinarith
  have uu : 100*(p^(e-i)*k)≤90*p^(e+1) := by nlinarith
  refine ⟨?_,by omega,hev.mul_left _,?_⟩
  · omega
  · intro q hq hne hd
    have hq':=evenBasePrime q hq
    rcases hq'.dvd_mul.mp hd with h|h
    · exact hne ((Nat.prime_dvd_prime_iff_eq hq' hp').mp (hq'.dvd_of_dvd_pow h))
    · exact hcop q hq h

theorem bounded_layer_card (p e i:ℕ) (hp:p∈evenBasePrimes) :
    (boundedLayer p e i).card ≤ 10 :=
  Finset.card_image_le.trans (bandK_props p (i+1) hp (by omega)).1

theorem bounded_layer_cover (p e i:ℕ) (hp:p∈evenBasePrimes) (r:ZMod p):
    ∃ T⊆boundedLayer p e i,(∑ d∈T,((d/p^(e-i):ℕ):ZMod p)⁻¹)=r := by
  obtain ⟨A,hA,ha⟩:=bandK_cover p (i+1) hp (by omega) r
  have hpow:0<p^(e-i):=pow_pos (evenBasePrime p hp).pos _
  refine ⟨A.image (fun k=>p^(e-i)*k),Finset.image_subset_image hA,?_⟩
  rw [Finset.sum_image (fun x hx y hy h=>Nat.eq_of_mul_eq_mul_left hpow h)]
  simpa [Nat.mul_div_cancel_left _ hpow] using ha

#print axioms bounded_layer_geometry
#print axioms bounded_layer_cover
end Erdos287.FreeLayerLift.Expanded
