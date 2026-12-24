module
public import AnchorDisplacementBand
@[expose] public section
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem displacement_band_50_199 (ys : List Nat)
    (hp : ∀ d ∈ 50::ys,0<d) (hg : smallGaps (50::ys))
    (hm : (50::ys).getLast (by simp)=199) (hn : ys.length=119)
    (he : unitSum (50::ys)=1) : False := by
  let k := ∑ i : Fin (50::ys).length, (sizeExtreme false 50 199 (50::ys).length i.val-(50::ys)[i.val]:Nat)
  have hbud := anchor_min_displacement_budget 50 199 ys (by decide) hp hg hm
  have hv : sizeMinMass 50 199 (50::ys).length=sizeMinMass 50 199 120 := by simp [hn]
  rw [←Nat.cast_sum] at hbud
  change sizeMinMass 50 199 (50::ys).length+(k:ℚ)/_ ≤ unitSum (50::ys) at hbud
  rw [hv,he] at hbud
  norm_num at hbud
  have hK : k ≤ 14 := by
    by_contra h
    have hge : (15:ℚ) ≤ k := by exact_mod_cast (show 15≤k by omega)
    have hnum : 1<sizeMinMass 50 199 120+(15:ℚ)/(198*197) := by decide +kernel
    linarith
  have hk : (∑ i : Fin (50::ys).length, (sizeExtreme false 50 199 (50::ys).length i.val-(50::ys)[i.val]:Nat)) = k := rfl
  interval_cases k
  · have h := displacement_mass_band 50 199 ys hp hg hm 30 (by omega) (by omega) 0 hk 110 110 (by decide) (by decide) (by decide) (by decide)
    rw [hv,he] at h
    have hc : sizeMinMass 50 199 120+(0:ℚ)/(110*111)<1 := by decide +kernel
    norm_num at h
    linarith [h.2]
  · have h := displacement_mass_band 50 199 ys hp hg hm 30 (by omega) (by omega) 1 hk 109 110 (by decide) (by decide) (by decide) (by decide)
    rw [hv,he] at h
    have hc : sizeMinMass 50 199 120+(1:ℚ)/(109*110)<1 := by decide +kernel
    norm_num at h
    linarith [h.2]
  · have h := displacement_mass_band 50 199 ys hp hg hm 30 (by omega) (by omega) 2 hk 107 111 (by decide) (by decide) (by decide) (by decide)
    rw [hv,he] at h
    have hc : sizeMinMass 50 199 120+(2:ℚ)/(107*108)<1 := by decide +kernel
    norm_num at h
    linarith [h.2]
  · have h := displacement_mass_band 50 199 ys hp hg hm 30 (by omega) (by omega) 3 hk 105 112 (by decide) (by decide) (by decide) (by decide)
    rw [hv,he] at h
    have hc : sizeMinMass 50 199 120+(3:ℚ)/(105*106)<1 := by decide +kernel
    norm_num at h
    linarith [h.2]
  · have h := displacement_mass_band 50 199 ys hp hg hm 30 (by omega) (by omega) 4 hk 103 113 (by decide) (by decide) (by decide) (by decide)
    rw [hv,he] at h
    have hc : sizeMinMass 50 199 120+(4:ℚ)/(103*104)<1 := by decide +kernel
    norm_num at h
    linarith [h.2]
  · have h := displacement_mass_band 50 199 ys hp hg hm 30 (by omega) (by omega) 5 hk 101 114 (by decide) (by decide) (by decide) (by decide)
    rw [hv,he] at h
    have hc : 1<sizeMinMass 50 199 120+(5:ℚ)/(114*113) := by decide +kernel
    norm_num at h
    linarith [h.1]
  · have h := displacement_mass_band 50 199 ys hp hg hm 30 (by omega) (by omega) 6 hk 99 115 (by decide) (by decide) (by decide) (by decide)
    rw [hv,he] at h
    have hc : 1<sizeMinMass 50 199 120+(6:ℚ)/(115*114) := by decide +kernel
    norm_num at h
    linarith [h.1]
  · have h := displacement_mass_band 50 199 ys hp hg hm 30 (by omega) (by omega) 7 hk 97 116 (by decide) (by decide) (by decide) (by decide)
    rw [hv,he] at h
    have hc : 1<sizeMinMass 50 199 120+(7:ℚ)/(116*115) := by decide +kernel
    norm_num at h
    linarith [h.1]
  · have h := displacement_mass_band 50 199 ys hp hg hm 30 (by omega) (by omega) 8 hk 95 117 (by decide) (by decide) (by decide) (by decide)
    rw [hv,he] at h
    have hc : 1<sizeMinMass 50 199 120+(8:ℚ)/(117*116) := by decide +kernel
    norm_num at h
    linarith [h.1]
  · have h := displacement_mass_band 50 199 ys hp hg hm 30 (by omega) (by omega) 9 hk 93 118 (by decide) (by decide) (by decide) (by decide)
    rw [hv,he] at h
    have hc : 1<sizeMinMass 50 199 120+(9:ℚ)/(118*117) := by decide +kernel
    norm_num at h
    linarith [h.1]
  · have h := displacement_mass_band 50 199 ys hp hg hm 30 (by omega) (by omega) 10 hk 91 119 (by decide) (by decide) (by decide) (by decide)
    rw [hv,he] at h
    have hc : 1<sizeMinMass 50 199 120+(10:ℚ)/(119*118) := by decide +kernel
    norm_num at h
    linarith [h.1]
  · have h := displacement_mass_band 50 199 ys hp hg hm 30 (by omega) (by omega) 11 hk 89 120 (by decide) (by decide) (by decide) (by decide)
    rw [hv,he] at h
    have hc : 1<sizeMinMass 50 199 120+(11:ℚ)/(120*119) := by decide +kernel
    norm_num at h
    linarith [h.1]
  · have h := displacement_mass_band 50 199 ys hp hg hm 30 (by omega) (by omega) 12 hk 87 121 (by decide) (by decide) (by decide) (by decide)
    rw [hv,he] at h
    have hc : 1<sizeMinMass 50 199 120+(12:ℚ)/(121*120) := by decide +kernel
    norm_num at h
    linarith [h.1]
  · have h := displacement_mass_band 50 199 ys hp hg hm 30 (by omega) (by omega) 13 hk 85 122 (by decide) (by decide) (by decide) (by decide)
    rw [hv,he] at h
    have hc : 1<sizeMinMass 50 199 120+(13:ℚ)/(122*121) := by decide +kernel
    norm_num at h
    linarith [h.1]
  · have h := displacement_mass_band 50 199 ys hp hg hm 30 (by omega) (by omega) 14 hk 83 123 (by decide) (by decide) (by decide) (by decide)
    rw [hv,he] at h
    have hc : 1<sizeMinMass 50 199 120+(14:ℚ)/(123*122) := by decide +kernel
    norm_num at h
    linarith [h.1]
#print axioms displacement_band_50_199

theorem displacement_band_30_132 (ys : List Nat)
    (hp : ∀ d ∈ 30::ys,0<d) (hg : smallGaps (30::ys))
    (hm : (30::ys).getLast (by simp)=132) (hn : ys.length=76)
    (he : unitSum (30::ys)=1) : False := by
  let k := ∑ i : Fin (30::ys).length, (sizeExtreme false 30 132 (30::ys).length i.val-(30::ys)[i.val]:Nat)
  have hbud := anchor_min_displacement_budget 30 132 ys (by decide) hp hg hm
  have hv : sizeMinMass 30 132 (30::ys).length=sizeMinMass 30 132 77 := by simp [hn]
  rw [←Nat.cast_sum] at hbud
  change sizeMinMass 30 132 (30::ys).length+(k:ℚ)/_ ≤ unitSum (30::ys) at hbud
  rw [hv,he] at hbud
  norm_num at hbud
  have hK : k ≤ 9 := by
    by_contra h
    have hge : (10:ℚ) ≤ k := by exact_mod_cast (show 10≤k by omega)
    have hnum : 1<sizeMinMass 30 132 77+(10:ℚ)/(131*130) := by decide +kernel
    linarith
  have hk : (∑ i : Fin (30::ys).length, (sizeExtreme false 30 132 (30::ys).length i.val-(30::ys)[i.val]:Nat)) = k := rfl
  interval_cases k
  · have h := displacement_mass_band 30 132 ys hp hg hm 26 (by omega) (by omega) 0 hk 82 82 (by decide) (by decide) (by decide) (by decide)
    rw [hv,he] at h
    have hc : sizeMinMass 30 132 77+(0:ℚ)/(82*83)<1 := by decide +kernel
    norm_num at h
    linarith [h.2]
  · have h := displacement_mass_band 30 132 ys hp hg hm 26 (by omega) (by omega) 1 hk 81 82 (by decide) (by decide) (by decide) (by decide)
    rw [hv,he] at h
    have hc : sizeMinMass 30 132 77+(1:ℚ)/(81*82)<1 := by decide +kernel
    norm_num at h
    linarith [h.2]
  · have h := displacement_mass_band 30 132 ys hp hg hm 26 (by omega) (by omega) 2 hk 79 83 (by decide) (by decide) (by decide) (by decide)
    rw [hv,he] at h
    have hc : sizeMinMass 30 132 77+(2:ℚ)/(79*80)<1 := by decide +kernel
    norm_num at h
    linarith [h.2]
  · have h := displacement_mass_band 30 132 ys hp hg hm 26 (by omega) (by omega) 3 hk 77 84 (by decide) (by decide) (by decide) (by decide)
    rw [hv,he] at h
    have hc : sizeMinMass 30 132 77+(3:ℚ)/(77*78)<1 := by decide +kernel
    norm_num at h
    linarith [h.2]
  · have h := displacement_mass_band 30 132 ys hp hg hm 26 (by omega) (by omega) 4 hk 75 85 (by decide) (by decide) (by decide) (by decide)
    rw [hv,he] at h
    have hc : 1<sizeMinMass 30 132 77+(4:ℚ)/(85*84) := by decide +kernel
    norm_num at h
    linarith [h.1]
  · have h := displacement_mass_band 30 132 ys hp hg hm 26 (by omega) (by omega) 5 hk 73 86 (by decide) (by decide) (by decide) (by decide)
    rw [hv,he] at h
    have hc : 1<sizeMinMass 30 132 77+(5:ℚ)/(86*85) := by decide +kernel
    norm_num at h
    linarith [h.1]
  · have h := displacement_mass_band 30 132 ys hp hg hm 26 (by omega) (by omega) 6 hk 71 87 (by decide) (by decide) (by decide) (by decide)
    rw [hv,he] at h
    have hc : 1<sizeMinMass 30 132 77+(6:ℚ)/(87*86) := by decide +kernel
    norm_num at h
    linarith [h.1]
  · have h := displacement_mass_band 30 132 ys hp hg hm 26 (by omega) (by omega) 7 hk 69 88 (by decide) (by decide) (by decide) (by decide)
    rw [hv,he] at h
    have hc : 1<sizeMinMass 30 132 77+(7:ℚ)/(88*87) := by decide +kernel
    norm_num at h
    linarith [h.1]
  · have h := displacement_mass_band 30 132 ys hp hg hm 26 (by omega) (by omega) 8 hk 67 89 (by decide) (by decide) (by decide) (by decide)
    rw [hv,he] at h
    have hc : 1<sizeMinMass 30 132 77+(8:ℚ)/(89*88) := by decide +kernel
    norm_num at h
    linarith [h.1]
  · have h := displacement_mass_band 30 132 ys hp hg hm 26 (by omega) (by omega) 9 hk 65 90 (by decide) (by decide) (by decide) (by decide)
    rw [hv,he] at h
    have hc : 1<sizeMinMass 30 132 77+(9:ℚ)/(90*89) := by decide +kernel
    norm_num at h
    linarith [h.1]
#print axioms displacement_band_30_132

theorem displacement_band_50_180 (ys : List Nat)
    (hp : ∀ d ∈ 50::ys,0<d) (hg : smallGaps (50::ys))
    (hm : (50::ys).getLast (by simp)=180) (hn : ys.length=110)
    (he : unitSum (50::ys)=1) : False := by
  let k := ∑ i : Fin (50::ys).length, (sizeExtreme false 50 180 (50::ys).length i.val-(50::ys)[i.val]:Nat)
  have hbud := anchor_min_displacement_budget 50 180 ys (by decide) hp hg hm
  have hv : sizeMinMass 50 180 (50::ys).length=sizeMinMass 50 180 111 := by simp [hn]
  rw [←Nat.cast_sum] at hbud
  change sizeMinMass 50 180 (50::ys).length+(k:ℚ)/_ ≤ unitSum (50::ys) at hbud
  rw [hv,he] at hbud
  norm_num at hbud
  have hK : k ≤ 4 := by
    by_contra h
    have hge : (5:ℚ) ≤ k := by exact_mod_cast (show 5≤k by omega)
    have hnum : 1<sizeMinMass 50 180 111+(5:ℚ)/(179*178) := by decide +kernel
    linarith
  have hk : (∑ i : Fin (50::ys).length, (sizeExtreme false 50 180 (50::ys).length i.val-(50::ys)[i.val]:Nat)) = k := rfl
  interval_cases k
  · have h := displacement_mass_band 50 180 ys hp hg hm 20 (by omega) (by omega) 0 hk 90 90 (by decide) (by decide) (by decide) (by decide)
    rw [hv,he] at h
    have hc : sizeMinMass 50 180 111+(0:ℚ)/(90*91)<1 := by decide +kernel
    norm_num at h
    linarith [h.2]
  · have h := displacement_mass_band 50 180 ys hp hg hm 20 (by omega) (by omega) 1 hk 89 90 (by decide) (by decide) (by decide) (by decide)
    rw [hv,he] at h
    have hc : sizeMinMass 50 180 111+(1:ℚ)/(89*90)<1 := by decide +kernel
    norm_num at h
    linarith [h.2]
  · have h := displacement_mass_band 50 180 ys hp hg hm 20 (by omega) (by omega) 2 hk 87 91 (by decide) (by decide) (by decide) (by decide)
    rw [hv,he] at h
    have hc : 1<sizeMinMass 50 180 111+(2:ℚ)/(91*90) := by decide +kernel
    norm_num at h
    linarith [h.1]
  · have h := displacement_mass_band 50 180 ys hp hg hm 20 (by omega) (by omega) 3 hk 85 92 (by decide) (by decide) (by decide) (by decide)
    rw [hv,he] at h
    have hc : 1<sizeMinMass 50 180 111+(3:ℚ)/(92*91) := by decide +kernel
    norm_num at h
    linarith [h.1]
  · have h := displacement_mass_band 50 180 ys hp hg hm 20 (by omega) (by omega) 4 hk 83 93 (by decide) (by decide) (by decide) (by decide)
    rw [hv,he] at h
    have hc : 1<sizeMinMass 50 180 111+(4:ℚ)/(93*92) := by decide +kernel
    norm_num at h
    linarith [h.1]
#print axioms displacement_band_50_180
end Erdos287
