import TerminalHaloRowGeneric
open scoped BigOperators
namespace Erdos287

/-- Joint residual mass cannot fall strictly between the sum of
row minima and the first available positive row increment. -/
theorem aggregate_min_gap (I:Finset ℕ) (x low:ℕ→ℚ) (δ t:ℚ)
    (hδ:0<δ) (hrows:∀ i∈I,x i=low i∨low i+δ≤x i)
    (ht:∑ i∈I,x i=t) (hlo:∑ i∈I,low i<t)
    (hhi:t<(∑ i∈I,low i)+δ):False:=by
  classical
  have hdiff:∀ i∈I,0≤x i-low i:=by
    intro i hi
    rcases hrows i hi with h|h <;> linarith
  have hsum:(∑ i∈I,(x i-low i))=t-(∑ i∈I,low i):=by rw [Finset.sum_sub_distrib,ht]
  by_cases he:∀ i∈I,x i=low i
  · have h:=Finset.sum_congr rfl he
    linarith
  · push_neg at he
    obtain ⟨i,hi,hh⟩:=he
    have hδi:δ≤x i-low i:=by
      rcases hrows i hi with hr|hr
      · contradiction
      · linarith
    have hle:=Finset.single_le_sum (f:=fun j=>x j-low j) hdiff hi
    linarith

/-- A rational nonzero gap whose denominator divides D is at
least 1/D in absolute value. -/
theorem grid_nonzero_gap (x:ℚ) (D:ℕ) (hD:0<D)
    (hden:x.den∣D) (hx:x≠0):1/(D:ℚ)≤|x|:=by
  have hd:0<x.den:=x.den_pos
  have hn:x.num≠0:=by
    intro h
    apply hx
    rw [←Rat.num_div_den x,h]
    simp
  have hn1:(1:ℤ)≤|x.num|:=by
    rcases le_total 0 x.num with h|h
    · rw [abs_of_nonneg h]; omega
    · rw [abs_of_nonpos h]; omega
  have hnq:(1:ℚ)≤|(x.num:ℚ)|:=by exact_mod_cast hn1
  have hdq:(0:ℚ)<x.den:=by exact_mod_cast hd
  have hDq:(0:ℚ)<D:=by exact_mod_cast hD
  have hle:(x.den:ℚ)≤D:=by exact_mod_cast Nat.le_of_dvd hD hden
  calc
    _≤1/(x.den:ℚ):=(div_le_div_iff_of_pos_left (by norm_num) hDq hdq).mpr hle
    _≤|(x.num:ℚ)|/(x.den:ℚ):=div_le_div_of_nonneg_right hnq hdq.le
    _=|x|:=by rw [←abs_of_pos hdq,←abs_div, Rat.num_div_den]
#print axioms aggregate_min_gap
#print axioms grid_nonzero_gap
end Erdos287
