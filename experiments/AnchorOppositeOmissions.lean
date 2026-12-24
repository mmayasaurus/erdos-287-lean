module
public import AnchorPrefixGapCount
public import AlternatingDefects
public import GapLowerSpan
@[expose] public section
namespace Erdos287
set_option maxHeartbeats 0

theorem opposite_omissions_force_unit_gap (xs : List Nat) (hg : smallGaps xs)
    (m n : Nat) (hord : m ≤ n) (hpar : (n-m)%2=1)
    (hlo : ∃ d ∈ xs,d<m) (hhi : ∃ d ∈ xs,n<d)
    (hm : m∉xs) (hn : n∉xs) :
    ∃ k, ∃ hk : k+1<xs.length, m ≤ xs[k]'(by omega) ∧ xs[k+1] ≤ n ∧
      xs[k+1]=xs[k]'(by omega)+1 := by
  classical
  let x : Nat → Nat := fun d=>if d ∈ xs then 1 else 0
  have hgap : ∀ i, m ≤ i → i<n → 1 ≤ x i+x (i+1) := by
    intro i hi hj
    obtain ⟨u,hu,hum⟩ := hlo
    obtain ⟨v,hv,hvn⟩ := hhi
    have hh := gap_two_internal_hit xs i hg ⟨u,hu,by omega⟩ ⟨v,hv,by omega⟩
    rcases hh with hh|hh <;> simp [x,hh]
  obtain ⟨d,hd1,hd2,hdd⟩ := opposite_zeros_force_defect x m n hord hpar (by simp [x,hm]) (by simp [x,hn]) hgap
  have hdm : d ∈ xs ∧ d+1 ∈ xs := by
    by_cases h1 : d ∈ xs <;> by_cases h2 : d+1 ∈ xs <;> simp [x,h1,h2] at hdd ⊢
  obtain ⟨k,hk,he⟩ := List.mem_iff_getElem.mp hdm.1
  obtain ⟨j,hj,he'⟩ := List.mem_iff_getElem.mp hdm.2
  have hpair := List.pairwise_iff_getElem.mp (smallGaps_ordered xs hg)
  have hkj : k<j := by
    by_contra hh
    by_cases h : j=k
    · subst j
      omega
    · have hv := hpair j k hj hk (by omega)
      omega
  have hdist := gap_index_distance xs hg k j hkj.le hj
  have hjk : j=k+1 := by omega
  subst j
  exact ⟨k,hj,by omega,by omega,by omega⟩

/-- Disjoint opposite-parity omission intervals force distinct unit gaps
before a specified selected denominator, hence a rectangle of displacement. -/
theorem opposite_omission_blocks_budget (a b : Nat) (ys : List Nat)
    (hg : smallGaps (a::ys)) (hm : (a::ys).getLast (by simp)=b)
    (t : Nat) (ht : t ≤ ys.length) (hr : b=a+ys.length+t)
    (i : Nat) (hi : i ≤ t)
    (S : Finset (Nat×Nat))
    (hS : ∀ u ∈ S, a<u.1 ∧ u.1<u.2 ∧ (u.2-u.1)%2=1 ∧
        u.2<(a::ys)[i]'(by simp;omega) ∧ u.1∉a::ys ∧ u.2∉a::ys)
    (hdis : ∀ u ∈ S, ∀ v ∈ S, u≠v → u.2 ≤ v.1 ∨ v.2 ≤ u.1) :
    (t+1-i)*S.card ≤ ∑ j : Fin (a::ys).length,
      (sizeExtreme false a b (a::ys).length j.val-(a::ys)[j.val]:Nat) := by
  classical
  have hw : ∀ u ∈ S, ∃ k, ∃ hk : k+1<(a::ys).length, u.1 ≤ (a::ys)[k]'(by omega) ∧
      (a::ys)[k+1] ≤ u.2 ∧ (a::ys)[k+1]=(a::ys)[k]'(by omega)+1 := by
    intro u hu
    obtain ⟨h1,h2,h3,h4,h5,h6⟩ := hS u hu
    exact opposite_omissions_force_unit_gap (a::ys) hg u.1 u.2 h2.le h3
      ⟨a,by simp,h1⟩ ⟨(a::ys)[i]'(by simp;omega),List.getElem_mem _,h4⟩ h5 h6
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
  have hR : R⊆Finset.range i := by
    intro k hk
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨hku,h1,h2,h3⟩ := hf u hu
    have h4 := (hS u hu).2.2.2.1
    have hpair := List.pairwise_iff_getElem.mp (smallGaps_ordered _ hg)
    apply Finset.mem_range.mpr
    by_contra hh
    have hle : i ≤ f u := by omega
    by_cases h : i=f u
    · have hv : (a::ys)[i]'(by simp;omega)=(a::ys)[f u]'(by omega) := by simp [h]
      omega
    · have hv := hpair i (f u) (by simp;omega) (by omega) (by omega)
      omega
  have hgap : ∀ k ∈ R, ∃ h : k+1<(a::ys).length,
      (a::ys)[k+1]'h=(a::ys)[k]'(by omega)+1 := by
    intro k hk
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨hku,h1,h2,h3⟩ := hf u hu
    exact ⟨hku,h3⟩
  have hres := prefix_certified_gaps_budget a b ys hg t ht hr i hi R hR hgap
  rwa [hc] at hres
#print axioms opposite_omissions_force_unit_gap
#print axioms opposite_omission_blocks_budget
end Erdos287
