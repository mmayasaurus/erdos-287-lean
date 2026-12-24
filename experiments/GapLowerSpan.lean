module
public import W242
@[expose] public section
namespace Erdos287
set_option maxHeartbeats 0

/-- In a gap-two list, the last denominator is at most the first
plus twice the number of gaps. -/
theorem gap_span_bound (a : Nat) (ys : List Nat) (hg : smallGaps (a::ys)) :
    ∀ b∈a::ys, b ≤ a+2*ys.length := by
  induction ys generalizing a with
  | nil => simp
  | cons c zs ih =>
    obtain ⟨hac,hc,hrest⟩ := hg
    intro b hb
    rcases List.mem_cons.mp hb with rfl|hb
    · omega
    · have h := ih c hrest b hb
      simp only [List.length_cons]
      omega

/-- More useful endpoint pressure: each gap-two list with at least
one element has a selected denominator in every two-integer block
strictly between its endpoints. -/
theorem gap_two_internal_hit (xs : List Nat) (n : Nat)
    (hg : smallGaps xs) (hlo : ∃ a∈xs,a<n) (hhi : ∃ b∈xs,n+1<b) :
    n∈xs ∨ n+1∈xs := by
  by_contra hn
  push_neg at hn
  exact no_internal_two_omissions xs n hg hlo hhi hn.1 hn.2

/-- A list with every term bounded above by M and reciprocal sum 1
has at most M entries. -/
theorem unit_sum_card_bound (xs : List Nat) (M : Nat)
    (hM : 0<M) (hpos : ∀ d∈xs,0<d) (hmax : ∀ d∈xs,d≤M)
    (he : unitSum xs=1) : xs.length ≤ M := by
  have h : (xs.length : ℚ) / M ≤ unitSum xs := by
    clear he
    induction xs with
    | nil => simp [unitSum]
    | cons a ys ih =>
      have ha := hpos a (by simp)
      have hb := hmax a (by simp)
      have hrec := ih (fun d hd=>hpos d (by simp [hd])) (fun d hd=>hmax d (by simp [hd]))
      have hm : (0:ℚ)<M := by exact_mod_cast hM
      have hapos : (0:ℚ)<a := by exact_mod_cast ha
      have hle : (a:ℚ)≤M := by exact_mod_cast hb
      have hterm : (1:ℚ)/M≤1/a := by
        exact (div_le_div_iff₀ hm hapos).mpr (by simpa using hle)
      simp only [List.length_cons,Nat.cast_add,Nat.cast_one,unitSum,List.map_cons,List.sum_cons] at *
      rw [add_div]
      linarith
  rw [he] at h
  have hm : (0:ℚ)<M := by exact_mod_cast hM
  have hh := (div_le_iff₀ hm).mp h
  exact_mod_cast (show (xs.length:ℚ)≤M by simpa using hh)

#print axioms gap_span_bound
#print axioms gap_two_internal_hit
#print axioms unit_sum_card_bound
end Erdos287
