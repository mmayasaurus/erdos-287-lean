import CompactDemandGridVariableExact
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem nearest_circular_mem_iff (p:ℕ) [NeZero p] (A:Finset (ZMod p)) (ell:ZMod p→ℕ)
    (hEll:∀ a∈A,ell a≤p) (z d:ZMod p) (hd:d∈A)
    (hmin:∀ a∈A,(z-d).val≤(z-a).val):
    z∈A.biUnion (fun a=>circularForwardBlock p a (ell a)) ↔
      (z-d).val<circularReach p A ell d := by
  classical
  let k:ℕ:=(z-d).val
  constructor
  · intro hz
    obtain ⟨a,ha,hz⟩:=Finset.mem_biUnion.mp hz
    obtain ⟨h,hh,heq⟩:=Finset.mem_image.mp hz
    have hhp:h<p:=(Finset.mem_range.mp hh).trans_le (hEll a ha)
    have hka:k≤h:=by
      have he:(z-a)=(h:ZMod p):=by rw [←heq];ring
      have hh':=hmin a ha
      change k≤(z-a).val at hh'
      rw [he,ZMod.val_natCast,Nat.mod_eq_of_lt hhp] at hh'
      exact hh'
    have hda:(d-a).val=h-k:=by
      have hc:((h-k:ℕ):ZMod p)=d-a:=by
        rw [Nat.cast_sub hka,show (k:ZMod p)=z-d from ZMod.natCast_zmod_val (z-d),←heq]
        ring
      have hv:=congrArg ZMod.val hc
      rw [ZMod.val_natCast,Nat.mod_eq_of_lt (by omega:h-k<p)] at hv
      exact hv.symm
    have hreach:ell a-(d-a).val≤circularReach p A ell d:=Finset.le_sup (f:=fun b=>ell b-(d-b).val) ha
    rw [hda] at hreach
    have :=Finset.mem_range.mp hh
    change k<circularReach p A ell d
    omega
  · intro hk
    obtain ⟨b,hb,hbmax⟩:=Finset.exists_max_image A (fun b=>ell b-(d-b).val) ⟨d,hd⟩
    have hreach:circularReach p A ell d≤ell b-(d-b).val:=Finset.sup_le (fun c hc=>hbmax c hc)
    have hjb:(d-b).val+k<ell b:=by change k<circularReach p A ell d at hk;omega
    apply Finset.mem_biUnion.mpr
    refine ⟨b,hb,Finset.mem_image.mpr ⟨(d-b).val+k,Finset.mem_range.mpr hjb,?_⟩⟩
    rw [Nat.cast_add,ZMod.natCast_zmod_val,show (k:ZMod p)=z-d from ZMod.natCast_zmod_val (z-d)]
    ring

theorem nearest_circular_missing_iff (p:ℕ) [NeZero p] (A:Finset (ZMod p)) (ell:ZMod p→ℕ)
    (hEll:∀ a∈A,ell a≤p) (z d:ZMod p) (hd:d∈A)
    (hmin:∀ a∈A,(z-d).val≤(z-a).val):
    z∉A.biUnion (fun a=>circularForwardBlock p a (ell a)) ↔
      circularReach p A ell d≤(z-d).val := by
  rw [nearest_circular_mem_iff p A ell hEll z d hd hmin,not_lt]

#print axioms nearest_circular_mem_iff
#print axioms nearest_circular_missing_iff
end Erdos287
