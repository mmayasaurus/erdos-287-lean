import MixedRadixExactCoverage
namespace Erdos287

/-- A multiplicative ladder of exact increments has linear digit
capacity but exponentially many consecutive attainable values
when weights are the place values. -/
def radixLadder (b:ℕ) : ℕ → List (ℕ×ℕ)
  | 0 => []
  | n+1 => (b^n,b-1)::radixLadder b n

theorem radix_ladder_span (b:ℕ) (hb:1 < b) (n:ℕ) :
    digitSpan (radixLadder b n) + 1 = b^n := by
  induction n with
  | zero => simp [radixLadder,digitSpan]
  | succ n ih =>
    simp only [radixLadder,digitSpan,pow_succ]
    have he:(b-1)+1=b:=by omega
    calc
      _=b^n*(b-1)+(digitSpan (radixLadder b n)+1):=by omega
      _=b^n*((b-1)+1):=by rw [ih,Nat.mul_add,Nat.mul_one]
      _=_:=by rw [he]

theorem radix_ladder_complete (b:ℕ) (hb:1 < b) (n:ℕ) :
    digitComplete (radixLadder b n) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    refine ⟨by positivity,?_,ih⟩
    rw [radix_ladder_span b hb n]

theorem radix_ladder_all (b:ℕ) (hb:1 < b) (n t:ℕ) (ht:t < b^n) :
    digitAttainable (radixLadder b n) t := by
  apply digit_complete_interval _ (radix_ladder_complete b hb n)
  have h:=radix_ladder_span b hb n
  omega

#print axioms radix_ladder_all
end Erdos287
