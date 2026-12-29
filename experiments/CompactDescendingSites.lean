import CompactDescendingTop
open scoped BigOperators
namespace Erdos287.FreeLayerLift.DescendingTopFamily
set_option maxHeartbeats 0
set_option maxRecDepth 100000

noncomputable def boundedLayer (F:DescendingTopFamily) (p e i:ℕ) : Finset ℕ :=
  (F.bandK p (i+1)).image (fun k=>p^(e-i)*k)

theorem bounded_layer_geometry (F:DescendingTopFamily) (B p e i:ℕ) (hp:p∈F.primes) (hi:i<e)
    (hlo: 90*p^(e+1)<100*B) (hhi:B<p^(e+1)) (hB:1000≤B)
    (d:ℕ) (hd:d∈F.boundedLayer p e i) :
    (B+4)/5<d ∧ d<B ∧ Even d ∧
    (∀ q:ℕ,q.Prime→p<q→¬q∣d) := by
  obtain ⟨k,hk,rfl⟩:=Finset.mem_image.mp hd
  obtain ⟨hev,hklo,hkhi,hcop⟩:=(F.bandK_props p (i+1) hp (by omega)).2 k hk
  have hp':=F.prime p hp
  have he : e-i+(i+1)=e+1 := by omega
  have hprod:p^(e-i)*p^(i+1)=p^(e+1):=by rw [←pow_add,he]
  have hl:=Nat.mul_le_mul_left (p^(e-i)) hklo
  have hu:=Nat.mul_le_mul_left (p^(e-i)) hkhi
  have ll : 21*p^(e+1)≤100*(p^(e-i)*k) := by nlinarith
  have uu : 100*(p^(e-i)*k)≤90*p^(e+1) := by nlinarith
  refine ⟨?_,by omega,hev.mul_left _,?_⟩
  · omega
  · intro q hq hlt hd
    have hq':=hq
    rcases hq'.dvd_mul.mp hd with h|h
    · exact (ne_of_gt hlt) ((Nat.prime_dvd_prime_iff_eq hq' hp').mp (hq'.dvd_of_dvd_pow h))
    · exact hcop q hq hlt.le h

theorem bounded_layer_card (F:DescendingTopFamily) (p e i:ℕ) (hp:p∈F.primes) :
    (F.boundedLayer p e i).card ≤ F.cap :=
  Finset.card_image_le.trans (F.bandK_props p (i+1) hp (by omega)).1

theorem bounded_layer_cover (F:DescendingTopFamily) (p e i:ℕ) (hp:p∈F.primes) (r:ZMod p):
    ∃ T⊆F.boundedLayer p e i,(∑ d∈T,((d/p^(e-i):ℕ):ZMod p)⁻¹)=r := by
  obtain ⟨A,hA,ha⟩:=F.bandK_cover p (i+1) hp (by omega) r
  have hpow:0<p^(e-i):=pow_pos (F.prime p hp).pos _
  refine ⟨A.image (fun k=>p^(e-i)*k),Finset.image_subset_image hA,?_⟩
  rw [Finset.sum_image (fun x hx y hy h=>Nat.eq_of_mul_eq_mul_left hpow h)]
  simpa [Nat.mul_div_cancel_left _ hpow] using ha

#print axioms bounded_layer_geometry
#print axioms bounded_layer_cover
end Erdos287.FreeLayerLift.DescendingTopFamily
