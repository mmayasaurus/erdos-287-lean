module
public import AnchorSizeEnvelope
@[expose] public section
namespace Erdos287
set_option maxHeartbeats 0

theorem gaps_of_adjacent_indices (xs : List Nat)
    (h : ∀ i (hi : i+1<xs.length), xs[i]'(by omega)<xs[i+1] ∧ xs[i+1]≤xs[i]'(by omega)+2) :
    smallGaps xs := by
  induction xs with
  | nil => trivial
  | cons a ys ih =>
    cases ys with
    | nil => trivial
    | cons b zs =>
      have h0 := h 0 (by simp)
      refine ⟨h0.1,h0.2,ih ?_⟩
      intro i hi
      have hh := h (i+1) (by simp at hi ⊢;omega)
      simpa [List.getElem_cons_succ] using hh

def sizeExtreme (upper : Bool) (a b n : Nat) : Nat → Nat :=
  if upper then fun i=>max (a+i) (b-2*(n-1-i))
  else fun i=>min (a+2*i) (b-(n-1-i))

theorem size_extreme_first (u : Bool) (a b n : Nat)
    (hn : 0<n) (hlo : a+n-1≤b) (hhi : b≤a+2*(n-1)) :
    sizeExtreme u a b n 0=a := by
  cases u <;> simp [sizeExtreme] <;> omega

theorem size_extreme_last (u : Bool) (a b n : Nat)
    (hn : 0<n) (hlo : a+n-1≤b) (hhi : b≤a+2*(n-1)) :
    sizeExtreme u a b n (n-1)=b := by
  cases u <;> simp [sizeExtreme] <;> omega

theorem size_extreme_step (u : Bool) (a b n i : Nat)
    (hn : 0<n) (hlo : a+n-1≤b) (hhi : b≤a+2*(n-1)) (hi : i+1<n) :
    sizeExtreme u a b n i < sizeExtreme u a b n (i+1) ∧
    sizeExtreme u a b n (i+1)≤sizeExtreme u a b n i+2 := by
  cases u <;> simp only [sizeExtreme,Bool.false_eq_true,↓reduceIte] <;> omega

/-- The pointwise envelopes are exact extrema at each feasible list length.
Both extremizing paths are gap-valid and have the prescribed endpoints. -/
theorem anchor_size_extreme_attained (u : Bool) (a b n : Nat)
    (ha : 0<a) (hn : 0<n) (hlo : a+n-1≤b) (hhi : b≤a+2*(n-1)) :
    ∃ ys : List Nat, (a::ys).length=n ∧ smallGaps (a::ys) ∧
      (a::ys).getLast (by simp)=b ∧ (∀ d∈a::ys,0<d) ∧
      unitSum (a::ys)=(if u then sizeMaxMass a b n else sizeMinMass a b n) := by
  let f : Nat→Nat := sizeExtreme u a b n
  let xs := (List.range n).map f
  have hl : xs.length=n := by simp [xs]
  have hget (i : Nat) (hi : i<xs.length) : xs[i]=f i := by simp [xs]
  have hg : smallGaps xs := by
    apply gaps_of_adjacent_indices
    intro i hi
    rw [hget i (by omega),hget (i+1) hi]
    exact size_extreme_step u a b n i hn hlo hhi (by omega)
  have hne : xs≠[] := by intro h; simp [h] at hl; omega
  have hhead : xs[0]'(by omega)=a := (hget 0 (by omega)).trans (size_extreme_first u a b n hn hlo hhi)
  have hlast : xs.getLast hne=b := by
    rw [←List.getElem_length_sub_one_eq_getLast (by omega),hget,hl]
    exact size_extreme_last u a b n hn hlo hhi
  have hp : ∀ d∈xs,0<d := by
    intro d hd
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hd
    rw [hget]
    dsimp [f]
    cases u <;> simp only [sizeExtreme,Bool.false_eq_true,↓reduceIte] <;> omega
  have hmass : unitSum xs=(if u then sizeMaxMass a b n else sizeMinMass a b n) := by
    unfold xs unitSum
    cases u <;> simp [List.map_map,Function.comp_def,f,sizeExtreme,sizeMaxMass,sizeMinMass]
    all_goals rfl
  cases he : xs with
  | nil => contradiction
  | cons d ys =>
    have hd : d=a := by simpa [he] using hhead
    subst d
    exact ⟨ys,by simpa [he] using hl,by simpa [he] using hg,by simpa [he] using hlast,by simpa [he] using hp,by simpa [he] using hmass⟩
#print axioms anchor_size_extreme_attained
end Erdos287
