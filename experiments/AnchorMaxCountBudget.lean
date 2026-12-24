module
public import AnchorMinIncrement
public import AnchorDisplacement
@[expose] public section
namespace Erdos287
set_option maxHeartbeats 0
theorem max_count_displacement (a b : Nat) (ys : List Nat)
    (ha : 0<a) (hp : ∀ d  ∈  a::ys,0<d) (hg : smallGaps (a::ys))
    (hm : (a::ys).getLast (by simp)=b) (he : unitSum (a::ys)=1)
    (t : Nat) (ht : 0<t) (htn : t ≤ ys.length) (hr : b=a+ys.length+t)
    (hnext : 1<sizeMinMass a b ((a::ys).length+1)) :
    (∑ i : Fin (a::ys).length, (sizeExtreme false a b (a::ys).length i.val-(a::ys)[i.val]:Nat)) *
      (a+2*t-1) < (b-1)*(b-2) := by
  have hsur := maximal_card_mass_surplus a b (a::ys).length t (by simp) ht (by simp;omega) (by simp;omega) hnext
  have hbud := anchor_min_displacement_budget a b ys ha hp hg hm
  rw [he,←Nat.cast_sum] at hbud
  let K := ∑ i : Fin (a::ys).length, (sizeExtreme false a b (a::ys).length i.val-(a::ys)[i.val]:Nat)
  change sizeMinMass a b (a::ys).length+(K:ℚ)/(((b-1:Nat):ℚ)*((b-2:Nat):ℚ)) ≤ 1 at hbud
  have hb1 : 0<b-1 := by omega
  have hb2 : 0<b-2 := by omega
  have hc : 0<a+2*t-1 := by omega
  have hD : (0:ℚ)<((b-1:Nat):ℚ)*((b-2:Nat):ℚ) := by positivity
  have hcq : (0:ℚ)<((a+2*t-1:Nat):ℚ) := by exact_mod_cast hc
  have hdiv : (K:ℚ)/(((b-1:Nat):ℚ)*((b-2:Nat):ℚ))<1/((a+2*t-1:Nat):ℚ) := by linarith
  have hh := (div_lt_div_iff₀ hD hcq).mp hdiv
  have hh' : (K:ℚ)*((a+2*t-1:Nat):ℚ)<((b-1:Nat):ℚ)*((b-2:Nat):ℚ) := by simpa using hh
  exact_mod_cast hh'
#print axioms max_count_displacement
end Erdos287
