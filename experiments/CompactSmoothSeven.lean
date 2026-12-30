import CompactLowerMenu
namespace Erdos287.FreeLayerLift
open scoped BigOperators
theorem smooth_seven (X:ℕ) (hX:7≤X):
    ∃ t:ℕ,0<t ∧ t≤X ∧ 3*X≤4*t ∧
      (∀ q:ℕ,q.Prime→7≤q→¬q∣t) := by
  let a:=Nat.log 2 (X/4)
  let v:=2^a
  have hv:0<v:=by dsimp [v];positivity
  have hl:4*v≤X:=by
    have h:=Nat.pow_log_le_self 2 (show X/4≠0 by omega)
    change v≤X/4 at h
    omega
  have hh:X<8*v:=by
    have h:=Nat.lt_pow_succ_log_self (by decide:1<2) (X/4)
    rw [pow_succ] at h
    change X/4<v*2 at h
    omega
  have hm:∃ m:ℕ,4≤m ∧ m≤6 ∧ m*v≤X ∧ 3*X≤4*(m*v):=by
    by_cases h6:6*v≤X
    · exact ⟨6,by decide,by decide,h6,by omega⟩
    by_cases h5:5*v≤X
    · exact ⟨5,by decide,by decide,h5,by omega⟩
    exact ⟨4,by decide,by decide,hl,by omega⟩
  obtain ⟨m,hml,hmh,hm1,hm2⟩:=hm
  refine ⟨m*v,by positivity,hm1,hm2,?_⟩
  intro q hq hqmin hd
  rcases hq.dvd_mul.mp hd with h|h
  · have :=Nat.le_of_dvd (show 0<m by omega) h
    omega
  · have :=Nat.le_of_dvd (by decide:0<2) (hq.dvd_of_dvd_pow h)
    omega

theorem small_smooth_multiplier (p r:ℕ) (hp:7≤p) (hr:0<r):
    ∃ t:ℕ,0<t ∧ t≤p^(r-1) ∧ 3*p^(r-1)≤4*t ∧
      (∀ q:ℕ,q.Prime→7≤q→¬q∣t) := by
  by_cases he:r=1
  · subst r
    exact ⟨1,by decide,by simp,by simp,fun q hq hq' h=>by have :=Nat.le_of_dvd (by decide:0<1) h;omega⟩
  apply smooth_seven
  have h:=Nat.pow_le_pow_right (show 0<p by omega) (show 1≤r-1 by omega)
  simp at h
  omega

noncomputable def smallSmoothT (p r:ℕ):ℕ :=
  if h:7≤p∧0<r then Classical.choose (small_smooth_multiplier p r h.1 h.2) else 1

theorem smallSmoothT_props (p r:ℕ) (hp:7≤p) (hr:0<r):
    0<smallSmoothT p r ∧ smallSmoothT p r≤p^(r-1) ∧ 3*p^(r-1)≤4*smallSmoothT p r ∧
      (∀ q:ℕ,q.Prime→7≤q→¬q∣smallSmoothT p r) := by
  simp only [smallSmoothT,dif_pos (show 7≤p∧0<r from ⟨hp,hr⟩)]
  exact Classical.choose_spec (small_smooth_multiplier p r hp hr)
#print axioms smallSmoothT_props
end Erdos287.FreeLayerLift
