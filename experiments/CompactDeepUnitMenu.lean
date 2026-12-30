import CompactDyadicFullConditional
open scoped BigOperators
namespace Erdos287.FreeLayerLift
set_option maxHeartbeats 0

/-- The deepest layers may use a new multiplier congruent to 1
modulo the product of all tracked odd primes. -/
def deepBase (p:ℕ):Finset ℕ :=
  if p=3 then {2,4} else if p=5 then {4,6,8} else if p<13 then smallTop p else denseTopMenu p

theorem deepBase_full (p:ℕ) (hp:p.Prime) (h3:3≤p):
    ∀ x:ZMod p,∃ T⊆deepBase p,(∑ k∈T,(k:ZMod p)⁻¹)=x := by
  by_cases h:p=3
  · subst p
    have hh:∀ x:ZMod 3,∃ T∈({2,4}:Finset ℕ).powerset,(∑ k∈T,(k:ZMod 3)⁻¹)=x:=by decide +kernel
    intro x;obtain ⟨T,hT,hx⟩:=hh x
    exact ⟨T,by simpa [deepBase] using Finset.mem_powerset.mp hT,hx⟩
  by_cases h5:p=5
  · subst p
    have hh:∀ x:ZMod 5,∃ T∈({4,6,8}:Finset ℕ).powerset,(∑ k∈T,(k:ZMod 5)⁻¹)=x:=by decide +kernel
    intro x;obtain ⟨T,hT,hx⟩:=hh x
    exact ⟨T,by simpa [deepBase] using Finset.mem_powerset.mp hT,hx⟩
  by_cases h13:p<13
  · have hs:p=7∨p=11:=by interval_cases p <;> norm_num at *
    simpa [deepBase,h,h5,h13] using smallTop_full p hs
  · simpa [deepBase,h,h5,h13] using denseTop_full_all p hp (by omega)

theorem deepBase_props (p:ℕ) (hp:p.Prime) (h3:3≤p):
    ∀ k∈deepBase p,Even k ∧ 0<k ∧ k≤max p 8 ∧
      (∀ q:ℕ,q.Prime→p≤q→¬q∣k) := by
  intro k hk
  by_cases h:p=3
  · subst p
    have hh:k=2∨k=4:=by simpa [deepBase] using hk
    rcases hh with rfl|rfl <;> refine ⟨by decide,by decide,by decide,?_⟩
    · intro q hq h3 hd
      have :=Nat.le_of_dvd (by decide:0<2) hd;omega
    · intro q hq h3 hd
      have h':q∣2:=hq.dvd_of_dvd_pow (show q∣2^2 from hd)
      have :=Nat.le_of_dvd (by decide:0<2) h';omega
  by_cases h5:p=5
  · subst p
    have hh:k=4∨k=6∨k=8:=by simpa [deepBase] using hk
    rcases hh with rfl|rfl|rfl <;> refine ⟨by decide,by decide,by decide,?_⟩ <;> intro q hq h5 hd
    · have :=Nat.le_of_dvd (by decide:0<4) hd;omega
    · have h':q∣2∨q∣3:=hq.dvd_mul.mp (show q∣2*3 from hd)
      rcases h' with h'|h' <;> have :=Nat.le_of_dvd (by decide:0<_) h' <;> omega
    · have h':q∣2:=hq.dvd_of_dvd_pow (show q∣2^3 from hd)
      have :=Nat.le_of_dvd (by decide:0<2) h';omega
  by_cases h13:p<13
  · have hs:p=7∨p=11:=by interval_cases p <;> norm_num at *
    have hk':k∈smallTop p:=by simpa [deepBase,h,h5,h13] using hk
    obtain ⟨he,_,_,hpos,hlt⟩:=(smallTop_props p hs).2 k hk'
    exact ⟨he,hpos,by omega,fun q hq hqp hd=>by have :=Nat.le_of_dvd hpos hd;omega⟩
  · have hk':k∈denseTopMenu p:=by simpa [deepBase,h,h5,h13] using hk
    obtain ⟨he,_,_,hn,hpos,hlt⟩:=denseTop_props p (by omega) k hk'
    exact ⟨he,hpos,by omega,hn⟩

def deepLo (p r:ℕ):ℕ :=
  if p=3 then (11*p^r+99)/100 else if p=5 then (11*p^r+199)/200
  else if p<13 then (3*p^(r-1)+3)/4 else (6*p^(r-1)+6)/7
def deepHi (p r:ℕ):ℕ :=
  if p=3 then p^r/5 else if p=5 then 11*p^r/100 else p^(r-1)

theorem deep_scaled_geometry (p r k t:ℕ) (hp:p.Prime) (h3:3≤p) (hr:0<r)
    (hk:k∈deepBase p) (hl:deepLo p r≤t) (hh:t≤deepHi p r):
    20*p^r≤100*(k*t) ∧ 100*(k*t)≤94*p^r := by
  by_cases h:p=3
  · subst p
    simp [deepLo,deepHi] at hl hh
    have hmem:k=2∨k=4:=by simpa [deepBase] using hk
    rcases hmem with rfl|rfl <;> omega
  by_cases h5:p=5
  · subst p
    simp [deepLo,deepHi] at hl hh
    have hmem:k=4∨k=6∨k=8:=by simpa [deepBase] using hk
    rcases hmem with rfl|rfl|rfl <;> omega
  have he:p^r=p*p^(r-1):=by rw [←pow_succ',show r-1+1=r by omega]
  by_cases h13:p<13
  · have hs:p=7∨p=11:=by interval_cases p <;> norm_num at *
    have hk':k∈smallTop p:=by simpa [deepBase,h,h5,h13] using hk
    obtain ⟨_,hkl,hkh,_,_⟩:=(smallTop_props p hs).2 k hk'
    simp [deepLo,deepHi,h,h5,h13] at hl hh
    rw [he]
    have h1:=Nat.mul_le_mul_right (p^(r-1)) hkl
    have h2:=Nat.mul_le_mul_left (100*k) (show 3*p^(r-1)≤4*t by omega)
    have h3:=Nat.mul_le_mul_right (p^(r-1)) hkh
    have h4:=Nat.mul_le_mul_left (100*k) hh
    constructor <;> nlinarith
  · have hk':k∈denseTopMenu p:=by simpa [deepBase,h,h5,h13] using hk
    obtain ⟨_,hkl,hkh,_,_,_⟩:=denseTop_props p (by omega) k hk'
    simp [deepLo,deepHi,h,h5,h13] at hl hh
    rw [he]
    have h1:=Nat.mul_le_mul_right (p^(r-1)) hkl
    have h2:=Nat.mul_le_mul_left (200*k) (show 6*p^(r-1)≤7*t by omega)
    have h3:=Nat.mul_le_mul_right (p^(r-1)) hkh
    have h4:=Nat.mul_le_mul_left (100*k) hh
    constructor <;> nlinarith

theorem deep_interval_width (p r C:ℕ) (hp:p.Prime) (h3:3≤p) (hr:0<r)
    (hbig:200*(C+1)≤p^(r-1)):
    0<deepLo p r ∧ deepLo p r+C≤deepHi p r := by
  have hpow:p^(r-1)≤p^r:=Nat.pow_le_pow_right (by omega) (by omega)
  by_cases h:p=3
  · subst p
    simp [deepLo,deepHi]
    omega
  by_cases h5:p=5
  · subst p
    simp [deepLo,deepHi]
    omega
  by_cases h13:p<13
  · simp [deepLo,deepHi,h,h5,h13]
    omega
  · simp [deepLo,deepHi,h,h5,h13]
    omega

#print axioms deepBase_full
#print axioms deepBase_props
#print axioms deep_scaled_geometry
#print axioms deep_interval_width
end Erdos287.FreeLayerLift
