import CompactReflectionPairRigidity
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- On cofactors at most K, a single reflected-pair target
is represented at most as often as the divisors of one pair product squared. -/
theorem inverse_collision_budget (p K l n:ℕ) [Fact p.Prime]
    (A:Finset ℕ) (hl:0 < l) (hn:0 < n) (hlb:l≤K) (hnb:n≤K) (hp:2*K^3 < p)
    (h:∀ i∈A,∃ j:ℕ,0 < i ∧ i≤K ∧ 0 < j ∧ j≤K ∧
      (i:ZMod p)⁻¹+(j:ZMod p)⁻¹=(l:ZMod p)⁻¹+(n:ZMod p)⁻¹):
    A.card≤((l*n)^2).divisors.card := by
  apply reciprocal_collision_divisor_bound A (l+n) (l*n) (by omega) (Nat.mul_pos hl hn)
  intro i hi
  obtain ⟨j,hi0,hib,hj0,hjb,he⟩:=h i hi
  refine ⟨j,hi0,hj0,?_⟩
  simpa [Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm] using (inverse_pair_rational_rigidity p K i j l n hi0 hj0 hl hn hib hjb hlb hnb hp he).symm

/-- A tighter bound using only divisors satisfying both cofactor endpoints. -/
def reciprocalIntervalDivisors (a b L K:ℕ):Finset ℕ :=
  (b^2).divisors.filter (fun d=>a*L≤d+b ∧ d+b≤a*K ∧
    a*L≤b^2/d+b ∧ b^2/d+b≤a*K)

theorem reciprocal_interval_collision_budget (A:Finset ℕ) (a b L K:ℕ) (ha:0 < a) (hb:0 < b)
    (h:∀ i∈A,∃ j:ℕ,0 < i ∧ L ≤ i ∧ i ≤ K ∧ 0 < j ∧ L ≤ j ∧ j ≤ K ∧ a*i*j=b*(i+j)):
    A.card≤(reciprocalIntervalDivisors a b L K).card := by
  classical
  let f:ℕ→ℕ:=fun i=>a*i-b
  have hsub:A.image f⊆reciprocalIntervalDivisors a b L K:=by
    intro d hd
    obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hd
    obtain ⟨j,hi0,hiL,hiK,hj0,hjL,hjK,he⟩:=h i hi
    obtain ⟨hi',hj',hh⟩:=reciprocal_sum_factor a b i j ha hb hi0 hj0 he
    have hq:b^2/(a*i-b)=a*j-b:=by
      rw [←hh,Nat.mul_div_cancel_left _ (by omega)]
    apply Finset.mem_filter.mpr
    refine ⟨Nat.mem_divisors.mpr ⟨⟨a*j-b,hh.symm⟩,by positivity⟩,?_⟩
    dsimp [f]
    rw [hq,Nat.sub_add_cancel hi'.le,Nat.sub_add_cancel hj'.le]
    exact ⟨Nat.mul_le_mul_left a hiL,Nat.mul_le_mul_left a hiK,Nat.mul_le_mul_left a hjL,Nat.mul_le_mul_left a hjK⟩
  have hinj:Set.InjOn f A:=by
    intro i hi j hj he
    obtain ⟨u,hi0,_,_,hu,_,_,hei⟩:=h i hi
    obtain ⟨v,hj0,_,_,hv,_,_,hej⟩:=h j hj
    have hip: b < a*i:=(reciprocal_sum_factor a b i u ha hb hi0 hu hei).1
    have hjp: b < a*j:=(reciprocal_sum_factor a b j v ha hb hj0 hv hej).1
    change a*i-b=a*j-b at he
    have he':a*i=a*j:=by omega
    exact Nat.eq_of_mul_eq_mul_left ha he'
  rw [←Finset.card_image_of_injOn hinj]
  exact Finset.card_le_card hsub

#print axioms inverse_collision_budget
#print axioms reciprocal_interval_collision_budget
end Erdos287
