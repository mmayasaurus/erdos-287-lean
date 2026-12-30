import CompactTinyLayer
open scoped BigOperators
namespace Erdos287.FreeLayerLift
set_option maxHeartbeats 0

theorem tiny_D_val (B p e:ℕ) (hp:p.Prime) (he:0<e)
    (hlo:p^e≤B) (hhi:B<p^(e+1)): (evenD B).factorization p=e := by
  have hpw:p≤p^e:=by
    calc p=p^1:=by simp
         _≤p^e:=Nat.pow_le_pow_right hp.pos (by omega)
  have hv:p^e∣evenD B:=Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hp.two_le.trans hpw,hlo⟩)
  have h1:e≤(evenD B).factorization p:=(hp.pow_dvd_iff_le_factorization (evenD_pos B).ne').mp hv
  have h2:¬e+1≤(evenD B).factorization p:=by
    intro hh
    have hpow:p^(e+1)∣evenD B:=(hp.pow_dvd_iff_le_factorization (evenD_pos B).ne').mpr hh
    obtain ⟨d,hd,hdiv⟩:=Erdos287.CompactPole.prime_power_lcm_carrier (Finset.Icc 2 B) p (e+1)
      hp (by omega) (fun d hd=>by have :=Finset.mem_Icc.mp hd;omega) hpow
    have hle:=Nat.le_of_dvd (by have :=Finset.mem_Icc.mp hd;omega) hdiv
    have hlim:d≤B:=(Finset.mem_Icc.mp hd).2
    omega
  omega

theorem tiny_layer_cover (p e i:ℕ) (hp:p=3∨p=5) (r:ZMod p):
    ∃ T⊆tinyLayer p e i,(∑ d∈T,((d/p^(e-i):ℕ):ZMod p)⁻¹)=r := by
  obtain ⟨A,hA,ha⟩:=(tinyMenu_props p (i+1) hp (by omega)).2.2 r
  have hpow:0<p^(e-i):=pow_pos (by omega) _
  refine ⟨A.image (fun k=>p^(e-i)*k),Finset.image_subset_image hA,?_⟩
  rw [Finset.sum_image (fun x hx y hy h=>Nat.eq_of_mul_eq_mul_left hpow h)]
  simpa [Nat.mul_div_cancel_left _ hpow] using ha

theorem tiny_row_lift (B p e:ℕ) (hp:p=3∨p=5) (hpos:0<e)
    (hpw:p^e≤B) (hlo:94*p^(e+1)<100*B) (hhi:100*B<99*p^(e+1)) (hB:1000≤B) (N:ℤ):
    ∃ T⊆tinyRow p e,(p:ℤ)^e∣N+∑ d∈T,((evenD B/d:ℕ):ℤ) := by
  have hp':p.Prime:=by rcases hp with rfl|rfl <;> decide
  apply complete_cofactor_lift (evenD B) p e hp' (evenD_pos B) (tiny_D_val B p e hp' hpos hpw (by omega))
    (tinyLayer p e) (fun i d=>d/p^(e-i)) N
  · intro i hi d hd
    have hg:=tiny_layer_geometry B p e i hp hi hlo hhi hB d hd
    obtain ⟨k,hk,rfl⟩:=Finset.mem_image.mp hd
    have hpow:0<p^(e-i):=pow_pos hp'.pos _
    rw [Nat.mul_div_cancel_left _ hpow]
    obtain ⟨hklo,_,_,hnd⟩:=(tinyMenu_props p (i+1) hp (by omega)).2.1 k hk
    refine ⟨by omega,Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨by omega,hg.2.1.le⟩),rfl,?_⟩
    intro hz
    exact hnd p hp' le_rfl ((ZMod.natCast_eq_zero_iff _ _).mp hz)
  · intro i hi
    exact tiny_layer_cover p e i hp

#print axioms tiny_row_lift
end Erdos287.FreeLayerLift
