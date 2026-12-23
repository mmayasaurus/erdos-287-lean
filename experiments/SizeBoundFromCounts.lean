module
public import SizeClassLift
@[expose] public section
namespace Erdos287
/-- If every lifted residue above a cardinality threshold has zero
count, a genuine matching subset cannot exceed that threshold. -/
theorem size_bound_from_exact_counts (p q K : Nat) (hp : 0<p) (hq : 0<q)
    (ws : List Nat) (hw : ∀ w∈ws,w%q=1%q)
    (x : Nat×Nat) (hx : x∈subsetSumSize ws) (hr : x.1%p=0)
    (hsize : x.2<q)
    (hzero : ∀ t<p*q, t%p=0 → K<t%q →
      residueCount (p*q) t (allSubsetSums ws)=0) : x.2≤K := by
  apply Nat.le_of_not_gt
  intro hn
  have hlt : K<x.2 := by omega
  let t := x.1%(p*q)
  have ht : t<p*q := Nat.mod_lt _ (Nat.mul_pos hp hq)
  have htp : t%p=0 := by
    dsimp [t]; rw [Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right p q),hr]
  have hts : t%q=x.2 := by
    dsimp [t]; rw [Nat.mod_mod_of_dvd _ (Nat.dvd_mul_left q p),
      subsetSumSize_class q ws hw x hx,Nat.mod_eq_of_lt hsize]
  have h0 := hzero t ht htp (by omega)
  have hm : x.1∈allSubsetSums ws := by
    rw [←subsetSumSize_sum]
    exact List.mem_map.mpr ⟨x,hx,rfl⟩
  have hmem : x.1∈(allSubsetSums ws).filter (fun z=>z%(p*q)==t%(p*q)) := by
    apply List.mem_filter.mpr
    refine ⟨hm,?_⟩
    simp [t,Nat.mod_mod]
  have hn' : 0<((allSubsetSums ws).filter (fun z=>z%(p*q)==t%(p*q))).length :=
    List.length_pos_of_mem hmem
  exact (Nat.ne_of_gt hn') h0
#print axioms size_bound_from_exact_counts
end Erdos287
