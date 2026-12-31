import CompactMassCountFixture
import Window
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem cleared_unit_sum (E:ℕ) (xs:List ℕ)
    (h:∀ x∈xs,0<x ∧ x∣E):
    ((E:ℚ)*unitSum xs)=(((xs.map (fun x=>E/x)).sum:ℕ):ℚ) := by
  induction xs with
  | nil => simp [unitSum]
  | cons x xs ih =>
    have hx:=h x (by simp)
    have ht:=ih (fun y hy=>h y (by simp [hy]))
    have hmul:((E/x:ℕ):ℚ)*(x:ℚ)=(E:ℚ):=by
      rw [←Nat.cast_mul,Nat.div_mul_cancel hx.2]
    have hq:(E:ℚ)*(1/(x:ℚ))=((E/x:ℕ):ℚ):=by
      have hxq:(x:ℚ)≠0:=by exact_mod_cast (Nat.ne_of_gt hx.1)
      rw [mul_one_div]
      exact (div_eq_iff hxq).2 hmul.symm
    change (E:ℚ)*(1/(x:ℚ)+unitSum xs)=((E/x+(xs.map (fun y=>E/y)).sum:ℕ):ℚ)
    rw [mul_add,hq,ht,Nat.cast_add]

theorem mass_count_no_real13 (U:List ℕ) (hU:U.Sublist massCountF) (hk:U.length=13):
    unitSum (massCountD++U)≠1 := by
  intro he
  have h:=cleared_unit_sum massCountE (massCountD++U) (by
    intro x hx
    rcases List.mem_append.mp hx with hD|hV
    · exact mass_count_denominators x (List.mem_append_left _ hD)
    · exact mass_count_denominators x (List.mem_append_right _ (hU.subset hV)))
  rw [he,mul_one,List.map_append,List.sum_append] at h
  have hn:massCountE=(massCountD.map (fun x=>massCountE/x)).sum+
      (U.map (fun x=>massCountE/x)).sum:=by exact_mod_cast h
  apply mass_count_no13
  exact ⟨U,hU,hk,by unfold massCountTarget;omega⟩

#print axioms mass_count_no_real13
end Erdos287
