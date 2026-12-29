import DivisorPowerBudget
import RoughAmbientPoly
import RoughPartnerDensity
open Filter
open scoped Topology BigOperators
namespace Erdos287
set_option maxHeartbeats 350000

/-- The total number of forbidden-site/quotient divisibility
incidences is bounded by the sum of the divisor counts of those sites. -/
theorem quotient_collision_average (G S:Finset ℕ) (t:ℕ→ℕ) (d M B:ℕ)
    (hd:0<d) (hinj:Set.InjOn t (↑G:Set ℕ))
    (hS:∀ x∈S,0<x∧x≤M∧x.divisors.card≤B) :
    ∑ i∈G,(S.filter (fun x=>d*t i∣x)).card≤S.card*B := by
  classical
  calc
    _=∑ x∈S,(G.filter (fun i=>d*t i∣x)).card:=by
      simp_rw [Finset.card_filter]
      exact Finset.sum_comm
    _≤∑ _x∈S,B:=by
      apply Finset.sum_le_sum
      intro x hx
      let I:=G.filter (fun i=>d*t i∣x)
      have hs:I.image t⊆x.divisors:=by
        intro y hy
        obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hy
        have hi':d*t i∣x:=(Finset.mem_filter.mp hi).2
        exact Nat.mem_divisors.mpr ⟨(dvd_mul_left (t i) d).trans hi',(hS x hx).1.ne'⟩
      rw [←Finset.card_image_of_injOn (s:=I) (hinj.mono (by intro i hi;exact (Finset.mem_filter.mp hi).1))]
      exact (Finset.card_le_card hs).trans (hS x hx).2.2
    _=_:=by simp

/-- A positive-density quotient family can avoid most collisions
even when the total number of previously reserved sites is large. -/
theorem quotient_choose_low_collision (G S:Finset ℕ) (t:ℕ→ℕ) (d M B C H:ℕ)
    (hd:0<d) (hH:0<H) (hG:H≤4*G.card)
    (hinj:Set.InjOn t (↑G:Set ℕ))
    (hS:∀ x∈S,0<x∧x≤M∧x.divisors.card≤B)
    (hbudget:4*S.card*B≤H*C) :
    ∃ i∈G,(S.filter (fun x=>d*t i∣x)).card≤C := by
  have hav:=quotient_collision_average G S t d M B hd hinj hS
  by_contra! hn
  have hne:G.Nonempty:=Finset.card_pos.mp (by omega)
  have hlt:∑ _i∈G,C<∑ i∈G,(S.filter (fun x=>d*t i∣x)).card:=
    Finset.sum_lt_sum_of_nonempty hne hn
  simp only [Finset.sum_const,nsmul_eq_mul] at hlt
  have h1:=Nat.mul_le_mul_right C hG
  have h2:=Nat.mul_lt_mul_of_pos_left (hlt.trans_le hav) (by decide:0<4)
  nlinarith only [h1,h2,hbudget]

/-- Uniform subpower divisor bound throughout the ambient interval. -/
theorem eventual_divisor_card_exponential (d:ℕ):
    ∀ᶠ r:ℕ in atTop,∀ x:ℕ,0<x→x≤2^(4*d*r)→x.divisors.card≤2^r := by
  let k:=4*d+2
  let C:=(k+1)^(k*2^k)
  filter_upwards [eventual_scaled_poly 1 0 C,eventually_ge_atTop (1:ℕ)] with r hC hr
  intro x hx hM
  have hr0:0<r:=by omega
  have hk:0<k:=by dsimp [k];omega
  have hpow:=divisor_power_budget x k hx hk
  have hC':C≤2^r:=by simpa using hC
  by_contra! h
  have hlt:(2^r)^k<x.divisors.card^k:=Nat.pow_lt_pow_left h hk.ne'
  have hup:x.divisors.card^k≤2^(r+4*d*r):=by
    rw [Nat.pow_add 2 r (4*d*r)]
    exact hpow.trans (Nat.mul_le_mul hC' hM)
  have he:r+4*d*r≤r*k:=by dsimp [k];nlinarith only [hr0]
  rw [←pow_mul] at hlt
  exact (not_lt_of_ge (hup.trans (Nat.pow_le_pow_right (by decide) he))) hlt
#print axioms quotient_collision_average
#print axioms quotient_choose_low_collision
#print axioms eventual_divisor_card_exponential
end Erdos287
