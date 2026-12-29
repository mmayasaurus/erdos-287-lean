import Mathlib.Tactic
namespace Erdos287
open scoped BigOperators

/-- An already-complete integer interval can be extended using a
new independent bounded digit of weight d if adjacent translates
overlap or touch. Unlike equal-step packing, the new weight can grow. -/
theorem complete_interval_add_digit (L R d c t : ℕ)
    (hLR:L  ≤  R) (hd:0 < d) (hwidth:d  ≤  R-L+1)
    (ht:L  ≤  t) (hu:t  ≤  R+d*c) :
    ∃ x j : ℕ, L  ≤  x ∧ x  ≤  R ∧ j  ≤  c ∧ x+d*j=t := by
  let j:=min c ((t-L)/d)
  have hj:j  ≤  c:=min_le_left _ _
  have hj':j  ≤  (t-L)/d:=min_le_right _ _
  have hmul:d*j  ≤  t-L:=by
    calc
      _  ≤  d*((t-L)/d):=Nat.mul_le_mul_left _ hj'
      _  ≤  t-L:=Nat.mul_div_le _ _
  let x:=t-d*j
  have hx:L  ≤  x:=by dsimp [x];omega
  have he:x+d*j=t:=by dsimp [x];omega
  have hxR:x  ≤  R:=by
    by_cases h:c ≤ (t-L)/d
    · have hjc:j=c:=min_eq_left h
      rw [hjc] at he
      omega
    · have hjc:j=(t-L)/d:=min_eq_right (by omega)
      have hv:(t-L)%d < d:=Nat.mod_lt _ hd
      have hv':(t-L)%d+d*((t-L)/d)=t-L:=Nat.mod_add_div _ _
      rw [hjc] at he
      omega
  exact ⟨x,j,hx,hxR,hj,he⟩

/-- A chain of digit menus is complete when each new increment
is smaller than one plus the existing span. -/
def digitSpan : List (ℕ×ℕ) → ℕ
  | [] => 0
  | z::zs => z.1*z.2+digitSpan zs

def digitComplete : List (ℕ×ℕ) → Prop
  | [] => True
  | z::zs => 0 < z.1 ∧ z.1  ≤  digitSpan zs + 1 ∧ digitComplete zs

def digitAttainable : List (ℕ×ℕ) → ℕ → Prop
  | [],t => t=0
  | z::zs,t => ∃ j ≤ z.2,∃ x, digitAttainable zs x ∧ x+z.1*j=t

theorem digit_complete_interval (zs:List (ℕ×ℕ)) (hz:digitComplete zs) :
    ∀ t ≤ digitSpan zs,digitAttainable zs t := by
  induction zs with
  | nil => simp [digitSpan,digitAttainable]
  | cons z zs ih =>
    intro t ht
    obtain ⟨hd,hw,hz'⟩:=hz
    have ht':t ≤ digitSpan zs+z.1*z.2:=by simpa [digitSpan,add_comm] using ht
    obtain ⟨x,j,hx,hxR,hj,hval⟩:=complete_interval_add_digit 0 (digitSpan zs) z.1 z.2 t
      (by omega) hd (by simpa using hw) (by omega) ht'
    exact ⟨j,hj,x,ih hz' x hxR,hval⟩

#print axioms complete_interval_add_digit
#print axioms digit_complete_interval
end Erdos287
