module
public import AnchorMaxSuffixGapCount
public import AnchorOppositeOmissions
@[expose] public section
namespace Erdos287
set_option maxHeartbeats 0
/-- Disjoint opposite-parity omission intervals force distinct unit gaps
after a specified selected denominator, hence a rectangle of displacement. -/
theorem max_opposite_omission_suffix_budget (a b : Nat) (ys : List Nat)
    (hg : smallGaps (a::ys)) (hm : (a::ys).getLast (by simp)=b)
    (t : Nat) (ht : t ≤ ys.length) (hr : b+t=a+2*ys.length)
    (i : Nat) (hi : t ≤ i) (hin : i ≤ ys.length)
    (S : Finset (Nat×Nat))
    (hS : ∀ u ∈ S, (a::ys)[i]'(by simp;omega)<u.1 ∧ u.1<u.2 ∧ (u.2-u.1)%2=1 ∧
        u.2<b ∧ u.1∉a::ys ∧ u.2∉a::ys)
    (hdis : ∀ u ∈ S, ∀ v ∈ S, u≠v → u.2 ≤ v.1 ∨ v.2 ≤ u.1) :
    (i+1-t)*S.card ≤ ∑ j : Fin (a::ys).length,
      ((a::ys)[j.val]-sizeExtreme true a b (a::ys).length j.val:Nat) := by
  classical
  have hw : ∀ u ∈ S, ∃ k, ∃ hk : k+1<(a::ys).length, u.1 ≤ (a::ys)[k]'(by omega) ∧
      (a::ys)[k+1] ≤ u.2 ∧ (a::ys)[k+1]=(a::ys)[k]'(by omega)+1 := by
    intro u hu
    obtain ⟨h1,h2,h3,h4,h5,h6⟩ := hS u hu
    exact opposite_omissions_force_unit_gap (a::ys) hg u.1 u.2 h2.le h3
      ⟨(a::ys)[i]'(by simp;omega),List.getElem_mem _,h1⟩ ⟨b,by rw [←hm]; exact List.getLast_mem _,h4⟩ h5 h6
  let f : Nat×Nat→Nat := fun u=>if hu:u ∈ S then Classical.choose (hw u hu) else 0
  have hf (u : Nat×Nat) (hu:u ∈ S) : ∃ hk : f u+1<(a::ys).length,
      u.1 ≤ (a::ys)[f u]'(by omega) ∧ (a::ys)[f u+1] ≤ u.2 ∧
      (a::ys)[f u+1]=(a::ys)[f u]'(by omega)+1 := by
    simpa only [f,dite_eq_left hu] using Classical.choose_spec (hw u hu)
  have hinj : Set.InjOn f ↑S := by
    intro u hu v hv he
    by_contra hne
    obtain ⟨hku,h1,h2,h3⟩ := hf u hu
    obtain ⟨hkv,h4,h5,h6⟩ := hf v hv
    rcases hdis u hu v hv hne with hh|hh <;> simp only [he] at h1 h2 h3 <;> omega
  let R := S.image f
  have hc : R.card=S.card := Finset.card_image_iff.mpr hinj
  have hR : R⊆Finset.Ico i ys.length := by
    intro k hk
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨hku,h1,h2,h3⟩ := hf u hu
    have h4 := (hS u hu).1
    have hpair := List.pairwise_iff_getElem.mp (smallGaps_ordered _ hg)
    apply Finset.mem_Ico.mpr
    constructor
    · by_contra hh
      have hv := hpair (f u) i (by omega) (by simp;omega) (by omega)
      omega
    · simp at hku
      omega
  have hgap : ∀ k ∈ R, ∃ h : k+1<(a::ys).length,
      (a::ys)[k+1]'h=(a::ys)[k]'(by omega)+1 := by
    intro k hk
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨hku,h1,h2,h3⟩ := hf u hu
    exact ⟨hku,h3⟩
  have hres := max_suffix_certified_gaps_budget a b ys hg hm t ht hr i hi hin R hR hgap
  rwa [hc] at hres
#print axioms opposite_omissions_force_unit_gap
#print axioms max_opposite_omission_suffix_budget
end Erdos287


