import GapWordAffineExact
import AnchorSizeEnvelope
namespace Erdos287
open scoped BigOperators

/-- Encode the successive differences of the actual denominator list. -/
def gapWordOf (a : ℕ) : List ℕ → List ℕ
  | [] => []
  | b::bs => (b-a)::gapWordOf b bs

theorem gap_word_of_valid (a : ℕ) (ys : List ℕ)
    (hg : smallGaps (a::ys)) :
    ∀ n∈gapWordOf a ys,n=1∨n=2 := by
  induction ys generalizing a with
  | nil => simp [gapWordOf]
  | cons b bs ih =>
    obtain ⟨hab,hb,hrest⟩ := hg
    intro n hn
    simp only [gapWordOf,List.mem_cons] at hn
    rcases hn with rfl|hn
    · omega
    · exact ih b hrest n hn

theorem gap_word_of_weight (w : ℕ→ℤ) (a : ℕ) (ys : List ℕ)
    (hg : smallGaps (a::ys)) :
    gapWordWeight w a (gapWordOf a ys) = (ys.map w).sum := by
  induction ys generalizing a with
  | nil => simp [gapWordOf,gapWordWeight]
  | cons b bs ih =>
    obtain ⟨hab,hb,hrest⟩ := hg
    simp only [gapWordOf,gapWordWeight,List.map_cons,List.sum_cons]
    have he : a+(b-a)=b := by omega
    rw [he,ih b hrest]

theorem gap_word_of_sum (a : ℕ) (ys : List ℕ) (hg : smallGaps (a::ys)) :
    a+(gapWordOf a ys).sum=(a::ys).getLast (by simp) := by
  induction ys generalizing a with
  | nil => simp [gapWordOf]
  | cons b bs ih =>
    obtain ⟨hab,hb,hrest⟩ := hg
    simp only [gapWordOf,List.sum_cons]
    rw [←Nat.add_assoc,show a+(b-a)=b by omega,ih b hrest]
    simp

theorem gap_word_of_length (a : ℕ) (ys : List ℕ) :
    (gapWordOf a ys).length=ys.length := by
  induction ys generalizing a with
  | nil => rfl
  | cons b bs ih => simp [gapWordOf,ih]

theorem gap_word_count_total (xs : List ℕ) (hx : ∀ n∈xs,n=1∨n=2) :
    xs.count 1+xs.count 2=xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hi := ih (fun n hn=>hx n (by simp [hn]))
    rcases hx x (by simp) with rfl|rfl <;> simp at * <;> omega

/-- For genuine gap-two lists, identical endpoints and term counts
determine the gap-count multiset. Thus the exact word congruence
passes to the original denominator formulation. -/
theorem same_count_gap_affine (w : ℕ→ℤ) (g : ℤ) (a b : ℕ) (xs ys : List ℕ)
    (hx : smallGaps (a::xs)) (hy : smallGaps (a::ys))
    (hl : xs.length=ys.length)
    (hxb : (a::xs).getLast (by simp)=b) (hyb : (a::ys).getLast (by simp)=b)
    (hstride : ∀ d, a+1≤d → d+1<b → w d ≡ w (d+1) [ZMOD g]) :
    (xs.map w).sum ≡ (ys.map w).sum [ZMOD g] := by
  let u := gapWordOf a xs
  let v := gapWordOf a ys
  have hu := gap_word_of_valid a xs hx
  have hv := gap_word_of_valid a ys hy
  have hcu := gap_word_count_total u hu
  have hcv := gap_word_count_total v hv
  have hlu := gap_word_of_length a xs
  have hlv := gap_word_of_length a ys
  have hsu := gap_word_of_sum a xs hx
  have hsv := gap_word_of_sum a ys hy
  rw [hxb] at hsu
  rw [hyb] at hsv
  have hu' : fixedGapWord (u.count 1) (u.count 2) u := ⟨rfl,rfl,hu⟩
  have hv' : fixedGapWord (v.count 1) (v.count 2) v := ⟨rfl,rfl,hv⟩
  have hsumu := fixed_gap_word_sum _ _ _ hu'
  have hsumv := fixed_gap_word_sum _ _ _ hv'
  have hcounts : u.count 1=v.count 1 ∧ u.count 2=v.count 2 := by
    dsimp [u,v] at *
    omega
  have hp := fixed_gap_word_perm (u.count 1) (u.count 2) u v hu'
    ⟨hcounts.1.symm,hcounts.2.symm,hv⟩
  have hm := gap_word_perm_modEq w g a u v hp hu (fun d hd hD=>hstride d hd (by
    change d+1<a+(gapWordOf a xs).sum at hD
    omega))
  change gapWordWeight w a (gapWordOf a xs) ≡ gapWordWeight w a (gapWordOf a ys) [ZMOD g] at hm
  simpa only [gap_word_of_weight w a xs hx,gap_word_of_weight w a ys hy] using hm

#print axioms same_count_gap_affine
end Erdos287
