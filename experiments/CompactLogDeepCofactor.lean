import CompactDeepUnitMenu
open scoped BigOperators
namespace Erdos287.FreeLayerLift
set_option maxHeartbeats 0

theorem deep_cofactor_menu_log (p r v M:ℕ) (P K:Finset ℕ)
    (hp:p.Prime) (hpP:p∈P) (h3:3≤p) (hr:0<r) (hv:0<v) (hM:0<M)
    (hP:∀ q∈P,q.Prime∧3≤q∧q∣M)
    (hbig:200*((deepBase p).card*K.card+1)*(2*M)+200≤p^(r-1)):
    ∃ F:Finset ℕ,F.card≤(deepBase p).card ∧
      (∀ k∈F,Even k∧20*p^r≤100*k∧100*k≤94*p^r∧
          k.factorization 2≤Nat.log 2 (max p 8)∧(∀ q∈P,p≤q→¬q∣k)∧v*k∉K) ∧
      (∀ x:ZMod p,∃ T⊆F,(∑ k∈T,(k:ZMod p)⁻¹)=x) := by
  let A:=deepBase p
  let X:=A.image (fun k=>v*k)
  let C:=(A.card*K.card+1)*(2*M)
  have hbig':200*(C+1)≤p^(r-1):=by dsimp [C,A];nlinarith
  obtain ⟨hl,hh⟩:=deep_interval_width p r C hp h3 hr hbig'
  have hc:X.card≤A.card:=Finset.card_image_le
  have hC:(X.card*K.card+1)*(2*M)≤C:=by
    have hh:=Nat.mul_le_mul_right K.card hc
    have h':X.card*K.card+1≤A.card*K.card+1:=by omega
    exact Nat.mul_le_mul_right _ h'
  obtain ⟨t,htl,hth,ht2,htp,havoid⟩:=bounded_unit_multiplier (deepLo p r) (deepHi p r) M X K hM hl (by omega)
  have ht:0<t:=by omega
  have hpt:¬p∣t:=htp p hp h3 (hP p hpP).2.2
  refine ⟨A.image (fun k=>k*t),Finset.card_image_le,?_,scaled_menu_full p hp A t ht hpt (deepBase_full p hp h3)⟩
  intro k hk
  obtain ⟨l,hl',rfl⟩:=Finset.mem_image.mp hk
  obtain ⟨hev,hpos,hmax,hnd⟩:=deepBase_props p hp h3 l hl'
  obtain ⟨hkl,hkh⟩:=deep_scaled_geometry p r l t hp h3 hr hl' htl hth
  refine ⟨hev.mul_right _,hkl,hkh,?_,?_,?_⟩
  · rw [odd_scale_preserves_v2 t l ht hpos ht2]
    have hpw:2^(l.factorization 2)∣l:=(Nat.Prime.pow_dvd_iff_le_factorization (by decide:Nat.Prime 2) hpos.ne').mpr le_rfl
    have hle:=Nat.le_of_dvd hpos hpw
    exact Nat.le_log_of_pow_le (by decide:1<2) (hle.trans hmax)
  · intro q hq hpq hd
    have hq':=(hP q hq).1
    rcases hq'.dvd_mul.mp hd with h|h
    · exact hnd q hq' hpq h
    · exact htp q hq' (hP q hq).2.1 (hP q hq).2.2 h
  · rw [←mul_assoc]
    exact havoid (v*l) (Finset.mem_image.mpr ⟨l,hl',rfl⟩) (by positivity)

#print axioms deep_cofactor_menu_log
end Erdos287.FreeLayerLift
