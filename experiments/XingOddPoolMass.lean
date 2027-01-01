import XingDyadicExactGrid
import XingOddLCMExact
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 500000

/-- Odd denominators in a dyadic half interval have total reciprocal
mass strictly below one. The cardinality estimate uses n↦n/2. -/
theorem xing_odd_pool_mass (h Y:ℕ) (hh:1≤h) (S:Finset ℕ)
    (hS:∀ n∈S,2^(3*h-1)≤n∧n≤2^(3*h)∧n∣xingOddLCM Y):
    ∑ n∈S,(1:ℚ)/n<1 := by
  let L:ℕ:=2^(3*h-1)
  have hL:0<L:=by positivity
  have hL2:2≤L:=Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : 1≤3*h-1)
  have hM:2^(3*h)=2*L:=by
    dsimp [L]
    conv_lhs=>rw [show 3*h=3*h-1+1 by omega,pow_add,pow_one]
    ring
  let T:=S.image (fun n=>n/2)
  have hodd:∀ n∈S,Odd n:=by
    intro n hn
    exact Odd.of_dvd_nat (xing_odd_lcm_odd Y) (hS n hn).2.2
  have hcard:T.card=S.card:=by
    apply Finset.card_image_of_injOn
    intro n hn m hm he
    obtain ⟨a,ha⟩:=hodd n hn
    obtain ⟨b,hb⟩:=hodd m hm
    change n/2=m/2 at he
    omega
  have hsub:T⊆Finset.Ico (L/2) L:=by
    intro j hj
    obtain ⟨n,hn,rfl⟩:=Finset.mem_image.mp hj
    obtain ⟨hlo,hhi,_⟩:=hS n hn
    obtain ⟨a,ha⟩:=hodd n hn
    rw [hM] at hhi
    exact Finset.mem_Ico.mpr ⟨by change L/2≤n/2;exact Nat.div_le_div_right hlo,by omega⟩
  have hcount:S.card≤L-L/2:=by
    rw [←hcard]
    exact (Finset.card_le_card hsub).trans_eq (Nat.card_Ico _ _)
  have hstrict:S.card<L:=by omega
  have hLQ:(0:ℚ)<L:=by exact_mod_cast hL
  calc
    _≤∑ _n∈S,(1:ℚ)/L:=by
      apply Finset.sum_le_sum
      intro n hn
      have hlo:L≤n:=(hS n hn).1
      have hnq:(0:ℚ)<n:=by exact_mod_cast hL.trans_le hlo
      exact (div_le_div_iff₀ hnq hLQ).mpr (by rw [one_mul,one_mul];exact_mod_cast hlo)
    _=(S.card:ℚ)/L:=by simp [div_eq_mul_inv]
    _<1:=(div_lt_iff₀ hLQ).mpr (by rw [one_mul];exact_mod_cast hstrict)

#print axioms xing_odd_pool_mass
end Erdos287
