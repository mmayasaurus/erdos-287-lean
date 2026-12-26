import Mathlib.Tactic
open scoped BigOperators
namespace Erdos287

/-- For arbitrary integer positions and nonnegative weights,
a cyclic interval of d residues modulo d+D has at least the
fraction d/(d+D) of all the weight, and is independent for
distance edges between d and D. Repeated positions are allowed.
This is a discrete version of the periodic random-shift bound. -/
abbrev shiftedBand (d m s x:ℕ):Prop := (x+s)%m<d

theorem periodic_band_independent (d D s x y:ℕ)
    (hd:0<d) (hD:d≤D) (hxy:d≤y-x ∧ y-x≤D) (horder:x≤y)
    (hx:shiftedBand d (d+D) s x) (hy:shiftedBand d (d+D) s y) : False := by
  unfold shiftedBand at hx hy
  have hm:0<d+D:=by omega
  have hxm:=Nat.mod_add_div (x+s) (d+D)
  have hym:=Nat.mod_add_div (y+s) (d+D)
  have hq:(x+s)/(d+D)≤(y+s)/(d+D):=Nat.div_le_div_right (by omega)
  by_cases he:(x+s)/(d+D)=(y+s)/(d+D)
  · rw [he] at hxm
    omega
  · have hq':(x+s)/(d+D)+1≤(y+s)/(d+D):=by omega
    have hh:=Nat.mul_le_mul_left (d+D) hq'
    rw [Nat.mul_add,Nat.mul_one] at hh
    omega

/-- A fixed x occurs for exactly d shifts among a full period. -/
theorem periodic_band_shift_count (d m x:ℕ) (hd:d≤m) (hm:0<m) :
    ((Finset.range m).filter (fun s=>shiftedBand d m s x)).card=d := by
  classical
  let S:=(Finset.range m).filter (fun s=>shiftedBand d m s x)
  have hi:Set.InjOn (fun s:ℕ=>(x+s)%m) (Finset.range m):=by
    intro s hs t ht he
    have hst:s≡t [MOD m]:=Nat.ModEq.add_left_cancel' x he
    exact Nat.ModEq.eq_of_lt_of_lt hst (Finset.mem_range.mp hs) (Finset.mem_range.mp ht)
  have he:S.image (fun s=>(x+s)%m)=Finset.range d:=by
    ext r
    constructor
    · intro hr
      obtain ⟨s,hs,rfl⟩:=Finset.mem_image.mp hr
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hs).2
    · intro hr
      have hrm:r<m:=(Finset.mem_range.mp hr).trans_le hd
      let s:=(r+m-x%m)%m
      have hs:s<m:=Nat.mod_lt _ hm
      have hxmod:x%m<m:=Nat.mod_lt _ hm
      have hh:(x+s)%m=r:=by
        dsimp [s]
        have hh:x%m+(r+m-x%m)=r+m:=by omega
        calc
          _=(x%m+(r+m-x%m)%m)%m:=by rw [Nat.add_mod x]; simp
          _=(x%m+(r+m-x%m))%m:=by rw [Nat.add_mod (x%m)]; simp
          _=r:=by rw [hh,Nat.add_mod_right,Nat.mod_eq_of_lt hrm]
      exact Finset.mem_image.mpr ⟨s,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hs,by unfold shiftedBand; rw [hh]; exact Finset.mem_range.mp hr⟩,hh⟩
  change S.card=d
  calc
    _=(S.image (fun s=>(x+s)%m)).card:=(Finset.card_image_of_injOn (fun s hs t ht h=>hi (Finset.mem_filter.mp hs).1 (Finset.mem_filter.mp ht).1 h)).symm
    _=d:=by rw [he,Finset.card_range]

theorem weighted_periodic_independence (V:Finset ℕ) (pos:ℕ→ℕ) (w:ℕ→ℚ)
    (d D:ℕ) (hd:0<d) (hD:d≤D) :
    ∃ S⊆V, (d:ℚ)*(∑ v∈V,w v)≤((d+D:ℕ):ℚ)*(∑ v∈S,w v) ∧
      ∀ x∈S,∀ y∈S,pos x≤pos y→¬(d≤pos y-pos x ∧ pos y-pos x≤D) := by
  classical
  let m:=d+D
  have hm:0<m:=by omega
  let score:=fun s:ℕ=>∑ v∈V.filter (fun i=>shiftedBand d m s (pos i)),w v
  have he:(∑ s∈Finset.range m,score s)=(d:ℚ)*(∑ v∈V,w v):=by
    dsimp [score]
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v hv
    rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,periodic_band_shift_count d m (pos v) (by omega) hm]
  obtain ⟨s,hs,hmax⟩:=Finset.exists_max_image (Finset.range m) score (Finset.nonempty_range_iff.mpr hm.ne')
  refine ⟨V.filter (fun i=>shiftedBand d m s (pos i)),Finset.filter_subset _ _,?_,?_⟩
  · have hh:=Finset.sum_le_sum hmax
    rw [he,Finset.sum_const,nsmul_eq_mul,Finset.card_range] at hh
    simpa [score,m] using hh
  · intro x hx y hy horder hdist
    exact periodic_band_independent d D s (pos x) (pos y) hd hD hdist horder
      (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
#print axioms periodic_band_independent
#print axioms periodic_band_shift_count
#print axioms weighted_periodic_independence
end Erdos287
