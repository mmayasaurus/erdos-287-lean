import CompactCofactorActualLift
import CompactPrimePole
open scoped BigOperators
namespace Erdos287.FreeLayerLift.Expanded
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def evenBasePrimes : Finset ℕ := {13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113}
def evenK (p:ℕ) : Finset ℕ := if p=13 then {2,4,6,8,10} else if p=17 then {2,4,6,8,10} else if p=19 then {2,4,6,8,10,12} else if p=23 then {2,4,6,8,10,12} else if p=29 then {2,4,6,8,10,12} else if p=31 then {2,4,6,8,10,12} else if p=37 then {2,4,6,8,10,12,14,16} else if p=41 then {2,4,6,8,10,12,14} else if p=43 then {2,4,6,8,10,12,14} else if p=47 then {2,4,6,8,10,12,14,16} else if p=53 then {2,4,6,8,10,12,14} else if p=59 then {2,4,6,8,10,12,14} else if p=61 then {2,4,6,8,10,12,14,16} else if p=67 then {2,4,6,8,10,12,14,16} else if p=71 then {2,4,6,8,10,12,14} else if p=73 then {2,4,6,8,10,12,14} else if p=79 then {2,4,6,8,10,12,14,16} else if p=83 then {2,4,6,8,10,12,14,16} else if p=89 then {2,4,6,8,10,12,14,16,18} else if p=97 then {2,4,6,8,10,12,14,16} else if p=101 then {2,4,6,8,10,12,14,16,18} else if p=103 then {2,4,6,8,10,12,14,16} else if p=107 then {2,4,6,8,10,12,14,16} else if p=109 then {2,4,6,8,10,12,14,16,18} else if p=113 then {2,4,6,8,10,12,14,16} else ∅
theorem evenBasePrime : ∀ p∈evenBasePrimes,p.Prime := by decide +kernel
theorem evenBaseMin : ∀ p∈evenBasePrimes,13≤p := by decide +kernel
theorem evenK_props : ∀ p∈evenBasePrimes,∀ k∈evenK p,2≤k∧k<p∧Even k := by decide +kernel
theorem evenK_cross : ∀ p∈evenBasePrimes,∀ q∈evenBasePrimes,∀ k∈evenK q,¬p∣k := by decide +kernel
theorem evenK_ratio : ∀ p∈evenBasePrimes,∀ k∈evenK p,12*k≤10*p := by decide +kernel
theorem evenK_cover13 : ∀ r:ZMod 13,∃ T∈(evenK 13).powerset,(∑ d∈T,(d:ZMod 13)⁻¹)=r := by decide +kernel
theorem evenK_cover17 : ∀ r:ZMod 17,∃ T∈(evenK 17).powerset,(∑ d∈T,(d:ZMod 17)⁻¹)=r := by decide +kernel
theorem evenK_cover19 : ∀ r:ZMod 19,∃ T∈(evenK 19).powerset,(∑ d∈T,(d:ZMod 19)⁻¹)=r := by decide +kernel
theorem evenK_cover23 : ∀ r:ZMod 23,∃ T∈(evenK 23).powerset,(∑ d∈T,(d:ZMod 23)⁻¹)=r := by decide +kernel
theorem evenK_cover29 : ∀ r:ZMod 29,∃ T∈(evenK 29).powerset,(∑ d∈T,(d:ZMod 29)⁻¹)=r := by decide +kernel
theorem evenK_cover31 : ∀ r:ZMod 31,∃ T∈(evenK 31).powerset,(∑ d∈T,(d:ZMod 31)⁻¹)=r := by decide +kernel
theorem evenK_cover37 : ∀ r:ZMod 37,∃ T∈(evenK 37).powerset,(∑ d∈T,(d:ZMod 37)⁻¹)=r := by decide +kernel
theorem evenK_cover41 : ∀ r:ZMod 41,∃ T∈(evenK 41).powerset,(∑ d∈T,(d:ZMod 41)⁻¹)=r := by decide +kernel
theorem evenK_cover43 : ∀ r:ZMod 43,∃ T∈(evenK 43).powerset,(∑ d∈T,(d:ZMod 43)⁻¹)=r := by decide +kernel
theorem evenK_cover47 : ∀ r:ZMod 47,∃ T∈(evenK 47).powerset,(∑ d∈T,(d:ZMod 47)⁻¹)=r := by decide +kernel
theorem evenK_cover53 : ∀ r:ZMod 53,∃ T∈(evenK 53).powerset,(∑ d∈T,(d:ZMod 53)⁻¹)=r := by decide +kernel
theorem evenK_cover59 : ∀ r:ZMod 59,∃ T∈(evenK 59).powerset,(∑ d∈T,(d:ZMod 59)⁻¹)=r := by decide +kernel
theorem evenK_cover61 : ∀ r:ZMod 61,∃ T∈(evenK 61).powerset,(∑ d∈T,(d:ZMod 61)⁻¹)=r := by decide +kernel
theorem evenK_cover67 : ∀ r:ZMod 67,∃ T∈(evenK 67).powerset,(∑ d∈T,(d:ZMod 67)⁻¹)=r := by decide +kernel
theorem evenK_cover71 : ∀ r:ZMod 71,∃ T∈(evenK 71).powerset,(∑ d∈T,(d:ZMod 71)⁻¹)=r := by decide +kernel
theorem evenK_cover73 : ∀ r:ZMod 73,∃ T∈(evenK 73).powerset,(∑ d∈T,(d:ZMod 73)⁻¹)=r := by decide +kernel
theorem evenK_cover79 : ∀ r:ZMod 79,∃ T∈(evenK 79).powerset,(∑ d∈T,(d:ZMod 79)⁻¹)=r := by decide +kernel
theorem evenK_cover83 : ∀ r:ZMod 83,∃ T∈(evenK 83).powerset,(∑ d∈T,(d:ZMod 83)⁻¹)=r := by decide +kernel
theorem evenK_cover89 : ∀ r:ZMod 89,∃ T∈(evenK 89).powerset,(∑ d∈T,(d:ZMod 89)⁻¹)=r := by decide +kernel
theorem evenK_cover97 : ∀ r:ZMod 97,∃ T∈(evenK 97).powerset,(∑ d∈T,(d:ZMod 97)⁻¹)=r := by decide +kernel
theorem evenK_cover101 : ∀ r:ZMod 101,∃ T∈(evenK 101).powerset,(∑ d∈T,(d:ZMod 101)⁻¹)=r := by decide +kernel
theorem evenK_cover103 : ∀ r:ZMod 103,∃ T∈(evenK 103).powerset,(∑ d∈T,(d:ZMod 103)⁻¹)=r := by decide +kernel
theorem evenK_cover107 : ∀ r:ZMod 107,∃ T∈(evenK 107).powerset,(∑ d∈T,(d:ZMod 107)⁻¹)=r := by decide +kernel
theorem evenK_cover109 : ∀ r:ZMod 109,∃ T∈(evenK 109).powerset,(∑ d∈T,(d:ZMod 109)⁻¹)=r := by decide +kernel
theorem evenK_cover113 : ∀ r:ZMod 113,∃ T∈(evenK 113).powerset,(∑ d∈T,(d:ZMod 113)⁻¹)=r := by decide +kernel
theorem evenK_cover (p:ℕ) (hp:p∈evenBasePrimes) (r:ZMod p):
    ∃ T⊆evenK p,(∑ d∈T,(d:ZMod p)⁻¹)=r := by
  simp [evenBasePrimes] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · obtain ⟨T,hT,hr⟩:=evenK_cover13 r
    exact ⟨T,Finset.mem_powerset.mp hT,hr⟩
  · obtain ⟨T,hT,hr⟩:=evenK_cover17 r
    exact ⟨T,Finset.mem_powerset.mp hT,hr⟩
  · obtain ⟨T,hT,hr⟩:=evenK_cover19 r
    exact ⟨T,Finset.mem_powerset.mp hT,hr⟩
  · obtain ⟨T,hT,hr⟩:=evenK_cover23 r
    exact ⟨T,Finset.mem_powerset.mp hT,hr⟩
  · obtain ⟨T,hT,hr⟩:=evenK_cover29 r
    exact ⟨T,Finset.mem_powerset.mp hT,hr⟩
  · obtain ⟨T,hT,hr⟩:=evenK_cover31 r
    exact ⟨T,Finset.mem_powerset.mp hT,hr⟩
  · obtain ⟨T,hT,hr⟩:=evenK_cover37 r
    exact ⟨T,Finset.mem_powerset.mp hT,hr⟩
  · obtain ⟨T,hT,hr⟩:=evenK_cover41 r
    exact ⟨T,Finset.mem_powerset.mp hT,hr⟩
  · obtain ⟨T,hT,hr⟩:=evenK_cover43 r
    exact ⟨T,Finset.mem_powerset.mp hT,hr⟩
  · obtain ⟨T,hT,hr⟩:=evenK_cover47 r
    exact ⟨T,Finset.mem_powerset.mp hT,hr⟩
  · obtain ⟨T,hT,hr⟩:=evenK_cover53 r
    exact ⟨T,Finset.mem_powerset.mp hT,hr⟩
  · obtain ⟨T,hT,hr⟩:=evenK_cover59 r
    exact ⟨T,Finset.mem_powerset.mp hT,hr⟩
  · obtain ⟨T,hT,hr⟩:=evenK_cover61 r
    exact ⟨T,Finset.mem_powerset.mp hT,hr⟩
  · obtain ⟨T,hT,hr⟩:=evenK_cover67 r
    exact ⟨T,Finset.mem_powerset.mp hT,hr⟩
  · obtain ⟨T,hT,hr⟩:=evenK_cover71 r
    exact ⟨T,Finset.mem_powerset.mp hT,hr⟩
  · obtain ⟨T,hT,hr⟩:=evenK_cover73 r
    exact ⟨T,Finset.mem_powerset.mp hT,hr⟩
  · obtain ⟨T,hT,hr⟩:=evenK_cover79 r
    exact ⟨T,Finset.mem_powerset.mp hT,hr⟩
  · obtain ⟨T,hT,hr⟩:=evenK_cover83 r
    exact ⟨T,Finset.mem_powerset.mp hT,hr⟩
  · obtain ⟨T,hT,hr⟩:=evenK_cover89 r
    exact ⟨T,Finset.mem_powerset.mp hT,hr⟩
  · obtain ⟨T,hT,hr⟩:=evenK_cover97 r
    exact ⟨T,Finset.mem_powerset.mp hT,hr⟩
  · obtain ⟨T,hT,hr⟩:=evenK_cover101 r
    exact ⟨T,Finset.mem_powerset.mp hT,hr⟩
  · obtain ⟨T,hT,hr⟩:=evenK_cover103 r
    exact ⟨T,Finset.mem_powerset.mp hT,hr⟩
  · obtain ⟨T,hT,hr⟩:=evenK_cover107 r
    exact ⟨T,Finset.mem_powerset.mp hT,hr⟩
  · obtain ⟨T,hT,hr⟩:=evenK_cover109 r
    exact ⟨T,Finset.mem_powerset.mp hT,hr⟩
  · obtain ⟨T,hT,hr⟩:=evenK_cover113 r
    exact ⟨T,Finset.mem_powerset.mp hT,hr⟩

def evenLayer (p e i:ℕ) : Finset ℕ := (evenK p).image (fun k=>p^(e-i)*k)
def evenRow (p e:ℕ) : Finset ℕ := (Finset.range e).biUnion (evenLayer p e)
def evenPool (e:ℕ→ℕ) : Finset ℕ := evenBasePrimes.biUnion (fun p=>evenRow p (e p))
def evenD (B:ℕ) : ℕ := (Finset.Icc 2 B).lcm id

theorem evenD_pos (B:ℕ):0<evenD B:=by
  unfold evenD
  apply Nat.pos_of_ne_zero
  apply Finset.lcm_ne_zero_iff.mpr
  intro d hd
  change d≠0
  have h:=Finset.mem_Icc.mp hd
  omega

theorem even_layer_geometry (B p e i:ℕ) (hp:p∈evenBasePrimes) (hi:i<e)
    (hB:∀ k∈evenK p,p^e*k<B) (d:ℕ) (hd:d∈evenLayer p e i) :
    ∃ k∈evenK p,d=p^(e-i)*k∧2<d∧d<B∧Even d := by
  obtain ⟨k,hk,rfl⟩:=Finset.mem_image.mp hd
  obtain ⟨hklo,hkhi,hke⟩:=evenK_props p hp k hk
  have hp':=evenBasePrime p hp
  have hj:0<e-i:=by omega
  have hpw:p≤p^(e-i):=by
    calc p=p^1:=by simp
         _≤p^(e-i):=Nat.pow_le_pow_right hp'.pos (by omega)
  have hpow:p^(e-i)≤p^e:=Nat.pow_le_pow_right hp'.pos (by omega)
  refine ⟨k,hk,rfl,?_,(Nat.mul_le_mul_right k hpow).trans_lt (hB k hk),?_⟩
  · have h:=evenBaseMin p hp
    nlinarith
  · exact hke.mul_left _

theorem even_row_cross (p q e:ℕ) (hp:p∈evenBasePrimes) (hq:q∈evenBasePrimes)
    (hn:p≠q) (d:ℕ) (hd:d∈evenRow q e):¬p∣d := by
  obtain ⟨i,hi,hr⟩:=Finset.mem_biUnion.mp hd
  obtain ⟨k,hk,rfl⟩:=Finset.mem_image.mp hr
  have hpk:¬p∣k:=evenK_cross p hp q hq k hk
  have hp':=evenBasePrime p hp
  intro h
  rcases hp'.dvd_mul.mp h with h|h
  · have hpq:=hp'.dvd_of_dvd_pow h
    exact hn ((Nat.prime_dvd_prime_iff_eq hp' (evenBasePrime q hq)).mp hpq)
  · exact hpk h

theorem even_row_carrier (p e d:ℕ) (hd:d∈evenRow p e) :p∣d:=by
  obtain ⟨i,hi,hr⟩:=Finset.mem_biUnion.mp hd
  obtain ⟨k,hk,rfl⟩:=Finset.mem_image.mp hr
  have hh:i<e:=Finset.mem_range.mp hi
  exact dvd_mul_of_dvd_left (dvd_pow_self p (by omega : e-i≠0)) _

theorem even_row_dis (p q:ℕ) (e:ℕ→ℕ) (hp:p∈evenBasePrimes) (hq:q∈evenBasePrimes)
    (hn:p≠q):Disjoint (evenRow p (e p)) (evenRow q (e q)):=by
  rw [Finset.disjoint_left]
  intro d hd hq'
  exact even_row_cross p q (e q) hp hq hn d hq' (even_row_carrier p (e p) d hd)

theorem even_layer_cover (p e i:ℕ) (hp:p∈evenBasePrimes) (r:ZMod p):
    ∃ T⊆evenLayer p e i,(∑ d∈T,((d/p^(e-i):ℕ):ZMod p)⁻¹)=r := by
  obtain ⟨A,hA,ha⟩:=evenK_cover p hp r
  have hp':=evenBasePrime p hp
  have hpow:0<p^(e-i):=pow_pos hp'.pos _
  refine ⟨A.image (fun k=>p^(e-i)*k),Finset.image_subset_image hA,?_⟩
  rw [Finset.sum_image (fun x hx y hy h=>Nat.eq_of_mul_eq_mul_left hpow h)]
  simpa [Nat.mul_div_cancel_left _ hpow] using ha

theorem evenD_val (B p e:ℕ) (hp:p∈evenBasePrimes) (he:0<e)
    (hlo:p^e≤B) (hhi:B<p^(e+1)): (evenD B).factorization p=e := by
  have hp':=evenBasePrime p hp
  have hpw:p≤p^e:=by
    calc p=p^1:=by simp
         _≤p^e:=Nat.pow_le_pow_right hp'.pos (by omega)
  have hv:p^e∣evenD B:=Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hp'.two_le.trans hpw,hlo⟩)
  have h1:e≤(evenD B).factorization p:=(hp'.pow_dvd_iff_le_factorization (evenD_pos B).ne').mp hv
  have h2:¬e+1≤(evenD B).factorization p:=by
    intro hh
    have hpow:p^(e+1)∣evenD B:=(hp'.pow_dvd_iff_le_factorization (evenD_pos B).ne').mpr hh
    obtain ⟨d,hd,hdiv⟩:=Erdos287.CompactPole.prime_power_lcm_carrier (Finset.Icc 2 B) p (e+1)
      hp' (by omega) (fun d hd=>by have :=Finset.mem_Icc.mp hd;omega) hpow
    have hle:=Nat.le_of_dvd (by have :=Finset.mem_Icc.mp hd;omega) hdiv
    have hlim: d≤B:=(Finset.mem_Icc.mp hd).2
    omega
  omega

#print axioms even_layer_geometry
#print axioms even_layer_cover
#print axioms evenD_val
end Erdos287.FreeLayerLift.Expanded
