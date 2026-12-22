module

public import CofactorCoverage
public import ResidueDP

@[expose] public section

namespace Erdos287

/-- Exclude a positive multiple of p using the attainable residues under
a different, small modulus. The total weight bounds the multiplier. -/
theorem omit_via_smallMod (p A c m : Nat) (cs : List Nat) (hp : 0 < p)
    (hpos : ∀ d ∈ cs, 0 < A/d)
    (hcheck : ∀ k ∈ List.range' 1 (((cs.map (fun d => A/d)).sum)/p),
      (p*k)%m ∉ reachableResidues m (cs.map (fun d => A/d))) :
    ∀ ks ∈ choices cs, p ∣ (ks.map (fun d => A/d)).sum → c ∉ ks := by
  intro ks hks hd hc
  have hs := choices_sublist hks
  let f := fun d => A/d
  have sum_le (l r : List Nat) (hm : l.Sublist r) : l.sum ≤ r.sum := by
    induction hm with
    | slnil => simp
    | cons a h ih => simp only [List.sum_cons]; omega
    | cons_cons a h ih => simp only [List.sum_cons]; omega
  have hsum := sum_le _ _ (hs.map f)
  have hwpos : 0 < (ks.map f).sum := by
    cases ks with
    | nil => simp at hc
    | cons a as =>
      have ha := hpos a (hs.subset (by simp))
      simpa only [List.map_cons,List.sum_cons] using Nat.lt_of_lt_of_le ha (Nat.le_add_right _ _)
  obtain ⟨k,hk⟩ := hd
  change (ks.map f).sum = p*k at hk
  have hkpos : 0 < k := by
    cases k <;> simp_all
  have hkle : k ≤ (cs.map f).sum/p := (Nat.le_div_iff_mul_le hp).2 (by
    rw [Nat.mul_comm, ← hk]; exact hsum)
  have hmem : k ∈ List.range' 1 ((cs.map f).sum/p) :=
    List.mem_range'.mpr ⟨k-1,by omega,by omega⟩
  have hr := reachable_of_sublist m (hs.map f)
  rw [hk] at hr
  exact hcheck k hmem hr

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem multiplier8_small_mod (c : Nat) :
    ∀ ks ∈ choices (List.range' 1 21), 165451571 ∣ (ks.map (fun k => 232792560/k)).sum → c ∉ ks :=
  omit_via_smallMod 165451571 232792560 c 19 _ (by decide) (by decide +kernel)
    (by decide +kernel)

#print axioms multiplier8_small_mod
end Erdos287
