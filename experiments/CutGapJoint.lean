module
public import CutLifetimeGraph
public import CrootDenseTail
@[expose] public section
namespace Erdos287
/-- The cut's mandatory future sites and a disjoint set of gap
edges contribute additive lower mass. A gap requirement cannot
double-count a site already required by the arithmetic. -/
theorem future_forced_gap_mass (B F E : List Nat)
    (hB : ∀ d∈B,0<d)
    (hF : F.Nodup) (hsub : ∀ d∈F,d∈B)
    (hE : E.Nodup)
    (hgap : ∀ n∈E,n∈B ∨ n+1∈B)
    (hsep : ∀ n∈E,∀ m∈E,n≠m→n+1<m ∨ m+1<n)
    (hdis : ∀ n∈E,n∉F ∧ n+1∉F) :
    unitSum F+unitSum (E.map (fun n=>n+1))≤unitSum B := by
  classical
  let f := fun n : Nat=>if n∈B then n else n+1
  let C := E.map f
  have hC : C.Nodup := by
    apply List.Nodup.map_on
    · intro n hn m hm he
      by_contra hne
      rcases hsep n hn m hm hne with h|h
      · dsimp [f] at he;split at he <;> split at he <;> omega
      · dsimp [f] at he;split at he <;> split at he <;> omega
    · exact hE
  have hc : ∀ d∈C,d∈B := by
    intro d hd
    obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hd
    dsimp [f];split
    · assumption
    · exact (hgap n hn).resolve_left (by assumption)
  have hd : ∀ a∈F,∀ b∈C,a≠b := by
    intro a ha b hb he
    obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hb
    subst a
    dsimp [f] at ha
    split at ha
    · exact (hdis n hn).1 ha
    · exact (hdis n hn).2 ha
  have hnd : (F++C).Nodup := List.nodup_append.mpr ⟨hF,hC,hd⟩
  have hsub' : ∀ d∈F++C,d∈B := by
    intro d hd
    rcases List.mem_append.mp hd with h|h
    · exact hsub d h
    · exact hc d h
  have hdom := rat_weighted_domination (fun d=>(1:Rat)/d) (F++C) B hnd hsub'
    (fun d=>div_nonneg (by decide) (Nat.cast_nonneg d))
  change unitSum (F++C)≤unitSum B at hdom
  rw [unitSum_append] at hdom
  have hgapC : ∀ n∈E,n∈C ∨ n+1∈C := by
    intro n hn
    have hf : f n∈C := List.mem_map.mpr ⟨n,hn,rfl⟩
    dsimp [f] at hf; split at hf
    · exact Or.inl hf
    · exact Or.inr hf
  have hfloor := dense_reservoir_pair_mass C E (fun d hd=>hB d (hc d hd)) hE hgapC hsep hC
  linarith

#print axioms future_forced_gap_mass
end Erdos287

namespace Erdos287
theorem cut_gap_joint_composite_fixture (B : List Nat)
    (hB : ∀ d∈B,9<d ∧ d≤22)
    (hend : 22∈B)
    (hg : ∀ n,10≤n→n<22→n∈B ∨ n+1∈B)
    (hs : unitSum ([5,6,8,9]++B)=1) : False := by
  have hp8 : 2^3∣(unitSum [5,6,8,9]).den := by decide +kernel
  have hp9 : 3^2∣(unitSum [5,6,8,9]).den := by decide +kernel
  have h16 := unique_future_carrier_forced [5,6,8,9] B 2 3 16 (by decide) (by decide)
    (fun d hd=>by have :=(hB d hd).1;omega) hp8
    (by intro d hd hdiv; obtain ⟨k,hk⟩ := hdiv;have := hB d hd;norm_num at hk;omega) hs
  have h18 := unique_future_carrier_forced [5,6,8,9] B 3 2 18 (by decide) (by decide)
    (fun d hd=>by have :=(hB d hd).1;omega) hp9
    (by intro d hd hdiv; obtain ⟨k,hk⟩ := hdiv;have := hB d hd;norm_num at hk;omega) hs
  have hfloor := future_forced_gap_mass B [16,18,22] [10,12,14,19]
    (fun d hd=>by have :=(hB d hd).1;omega)
    (by decide)
    (by intro d hd; simp at hd; rcases hd with rfl|rfl|rfl <;> assumption)
    (by decide)
    (by intro n hn; have hh : 10≤n ∧ n<22 := (show ∀ n∈([10,12,14,19]:List Nat),10≤n ∧ n<22 by decide) n hn;exact hg n hh.1 hh.2)
    (by decide) (by decide)
  have hm : unitSum [16,18,22]+unitSum (([10,12,14,19]:List Nat).map (fun n=>n+1))=(46127:Rat)/102960 := by decide +kernel
  rw [hm] at hfloor
  rw [unitSum_append] at hs
  have hpre : unitSum [5,6,8,9]=(217:Rat)/360 := by decide +kernel
  rw [hpre] at hs
  linarith
#print axioms cut_gap_joint_composite_fixture
end Erdos287
