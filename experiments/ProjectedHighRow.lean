module
public import RowSupportHeight
public import Mathlib.Tactic
@[expose] public section
namespace Erdos287.ProjectedHighRow
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def fixed : List ℕ := (List.range' 16 28).filter (fun n=>decide (n∉[28,35,42]))
def optional (x y z : Bool) : List ℕ :=
    (if x then [28] else [])++(if y then [35] else [])++(if z then [42] else [])
def actual (x y z : Bool) : List ℕ := fixed++optional x y z
theorem fixed_dvd : ∀ d∈fixed, 7∣d → d/7∣60 := by
  have h : (fixed.all fun d=>decide (7∣d → d/7∣60))=true := by decide +kernel
  intro d hd
  exact of_decide_eq_true (List.all_eq_true.mp h d hd)
theorem fixed_residue :
    ((fixed.filter (fun d=>decide (7∣d))).map (fun d=>60/(d/7))).sum%7=6 := by decide +kernel
-- The cleared weights 15,12,10 are 1,5,3 mod 7, a unit times inverse residues.
theorem projected_row (x y z : Bool) (he : numer (actual x y z)=denom (actual x y z)) :
    x≠y ∧ y=z := by
  have hp : Nat.Prime 7 := by decide
  have hprime : ∀ q:ℕ,q∣7 → 1<q → q<7 → False := by
    intro q hq h1 h2
    rcases (Nat.dvd_prime hp).mp hq with h|h <;> omega
  have hpos : ∀ d∈actual x y z,0<d := by
    intro d hd
    rcases List.mem_append.mp hd with hf|ho
    · exact of_decide_eq_true ((List.all_eq_true.mp (show (fixed.all fun n=>decide (0<n))=true by decide +kernel)) d hf)
    · cases x <;> cases y <;> cases z <;> simp [optional] at ho <;> omega
  have hdiv : ∀ d∈actual x y z,7^1∣d → d/7^1∣60 := by
    intro d hd hv
    rw [pow_one] at hv ⊢
    rcases List.mem_append.mp hd with hf|ho
    · exact fixed_dvd d hf hv
    · have h : ((optional x y z).all fun d=>decide (7∣d → d/7∣60))=true := by
        cases x <;> cases y <;> cases z <;> decide +kernel
      exact of_decide_eq_true (List.all_eq_true.mp h d ho) hv
  have hr := top_layer_congruence 7 0 60 (actual x y z) (by decide) hprime hpos he hdiv
  rw [pow_one] at hr
  unfold actual at hr
  rw [List.filter_append,List.map_append,List.sum_append] at hr
  have hm := Nat.mod_eq_zero_of_dvd hr
  rw [Nat.add_mod,fixed_residue] at hm
  cases x <;> cases y <;> cases z <;> simp [optional] at hm ⊢
theorem row_exact_menu (x y z : Bool) :
    ((if x then 1 else 0)+(if y then 5 else 0)+(if z then 3 else 0))%7=(1:ℕ) ↔
    x≠y ∧ y=z := by cases x <;> cases y <;> cases z <;> decide +kernel
theorem both_projections :
    ((1:ℕ)+0+0)%7=1 ∧ (0+5+3)%7=1 := by decide +kernel
theorem high : (7:ℕ)^2>43 := by decide
theorem mass_envelope :
    unitSum fixed<1 ∧ 1<unitSum (actual true true true) := by decide +kernel
#print axioms projected_row
#print axioms row_exact_menu
#print axioms mass_envelope
end Erdos287.ProjectedHighRow
