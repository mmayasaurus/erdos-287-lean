import IntervalLCMReserve
import TerminalEntropyFactor
open scoped BigOperators
namespace Erdos287

/-- A short reserve of distinct denominators has a lower bound
on its own natural integer grid, even if its sites are sparse. -/
theorem narrow_reserve_grid_lower (S:Finset ℕ) (a b:ℕ) (ha:0<a)
    (hS:S⊆Finset.Icc a b) :
    a^S.card≤S.lcm id*(b-a).factorial := by
  have h₁:a^S.card≤∏ n∈S,n:=by
    rw [←Finset.prod_const]
    exact Finset.prod_le_prod' (fun n hn=>(Finset.mem_Icc.mp (hS hn)).1)
  have hp:0<S.lcm id*(b-a).factorial:=Nat.mul_pos
    (Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr (fun n hn=>(ha.trans_le (Finset.mem_Icc.mp (hS hn)).1).ne'))) (Nat.factorial_pos _)
  exact h₁.trans (Nat.le_of_dvd hp (interval_product_dvd_lcm_factorial S a b ha hS))

/-- If the natural grid interval has more points than binary masks,
no choice of weights can fill that interval. The grid lower bound
gives a sufficient condition without constructing the exact LCM. -/
theorem narrow_reserve_grid_not_full (S:Finset ℕ) (a b:ℕ)
    (ha:0<a) (hS:S⊆Finset.Icc a b)
    (hlarge:(2^S.card*a)*(b-a).factorial<a^S.card)
    :
    2^S.card < S.lcm id/a+1 := by
  have h₁:=narrow_reserve_grid_lower S a b ha hS
  have h₂:2^S.card*a<S.lcm id:=by
    by_contra! hn
    have hh:=Nat.mul_le_mul_right (b-a).factorial hn
    omega
  have h₃:2^S.card≤S.lcm id/a:=(Nat.le_div_iff_mul_le ha).mpr h₂.le
  omega

/-- Cardinality obstruction for an entire run of grid numerators, for
any choice of weights (not only reciprocals). -/
theorem narrow_reserve_no_full_numerator_interval (S:Finset ℕ) (a b:ℕ)
    (ha:0<a) (hS:S⊆Finset.Icc a b)
    (hlarge:(2^S.card*a)*(b-a).factorial<a^S.card)
    (w:ℕ→ℚ) (offset:ℕ) (hD:0<S.lcm id) :
    ¬ (Finset.range (S.lcm id/a+1)).image (fun i=>((offset+i:ℕ):ℚ)/(S.lcm id:ℕ))⊆subsetValues S w := by
  intro hsub
  have hcard:=Finset.card_le_card hsub
  have hi:Set.InjOn (fun i:ℕ=>((offset+i:ℕ):ℚ)/(S.lcm id:ℕ)) (Finset.range (S.lcm id/a+1)):=by
    intro i hi j hj he
    have hd:((S.lcm id:ℕ):ℚ)≠0:=by exact_mod_cast hD.ne'
    have h:((offset+i:ℕ):ℚ)=(offset+j:ℕ):=(div_left_inj' hd).mp he
    exact_mod_cast (show (i:ℚ)=j by push_cast at h; linarith)
  rw [Finset.card_image_of_injOn hi,Finset.card_range] at hcard
  have hh:(subsetValues S w).card≤2^S.card:=Finset.card_image_le.trans (by rw [Finset.card_powerset])
  have hb:=narrow_reserve_grid_not_full S a b ha hS hlarge
  omega

#print axioms narrow_reserve_no_full_numerator_interval
#print axioms narrow_reserve_grid_lower
#print axioms narrow_reserve_grid_not_full
end Erdos287
