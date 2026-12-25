module
public import RowSupportHeight
public import Mathlib.Tactic
@[expose] public section
namespace Erdos287
namespace ExactOneTriangle
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def fixed : List ℕ := (List.range' 538 983).filter
  (fun n=>decide (n%49≠0 ∧ n%121≠0 ∧ n%169≠0 ∧ n∉[858,1365,1463,917,1261,1397]))
def optional (x y z : Bool) : List ℕ :=
    (if x then [858] else [])++(if y then [1365] else [])++(if z then [1463] else [])
def actual (x y z : Bool) : List ℕ := fixed++optional x y z
def A7 : ℕ := 77533096395150587513824536198492387621359245735364064966970566646588283919791145936000
theorem fixed_dvd7 : ∀ d∈fixed, 7∣d → d/7∣A7 := by
  have h : (fixed.all fun d=>decide (7∣d → d/7∣A7))=true := by decide +kernel
  intro d hd
  exact of_decide_eq_true (List.all_eq_true.mp h d hd)
theorem fixed_residue7 :
    ((fixed.filter (fun d=>decide (7∣d))).map (fun d=>A7/(d/7))).sum%7=5 := by decide +kernel
theorem row7 (x y z : Bool) (he : numer (actual x y z)=denom (actual x y z)) :
    y≠z := by
  have hp : Nat.Prime 7 := by decide
  have hprime : ∀ q:ℕ,q∣7 → 1<q → q<7 → False := by
    intro q hq h1 h2
    rcases (Nat.dvd_prime hp).mp hq with h|h <;> omega
  have hpos : ∀ d∈actual x y z,0<d := by
    intro d hd
    rcases List.mem_append.mp hd with hf|ho
    · exact of_decide_eq_true ((List.all_eq_true.mp (show (fixed.all fun n=>decide (0<n))=true by decide +kernel)) d hf)
    · cases x <;> cases y <;> cases z <;> simp [optional] at ho <;> omega
  have hdiv : ∀ d∈actual x y z,7^1∣d → d/7^1∣A7 := by
    intro d hd hv
    rw [pow_one] at hv ⊢
    rcases List.mem_append.mp hd with hf|ho
    · exact fixed_dvd7 d hf hv
    · have h : ((optional x y z).all fun d=>decide (7∣d → d/7∣A7))=true := by
        cases x <;> cases y <;> cases z <;> decide +kernel
      exact of_decide_eq_true (List.all_eq_true.mp h d ho) hv
  have hr := top_layer_congruence 7 0 A7 (actual x y z) (by decide) hprime hpos he hdiv
  rw [pow_one] at hr
  unfold actual at hr
  rw [List.filter_append,List.map_append,List.sum_append] at hr
  have hm := Nat.mod_eq_zero_of_dvd hr
  rw [Nat.add_mod,fixed_residue7] at hm
  cases x <;> cases y <;> cases z <;> simp [optional,A7] at hm ⊢ <;> omega
def A11 : ℕ := 2227964009753093787388179558907203053193254080008336000
theorem fixed_dvd11 : ∀ d∈fixed, 11∣d → d/11∣A11 := by
  have h : (fixed.all fun d=>decide (11∣d → d/11∣A11))=true := by decide +kernel
  intro d hd
  exact of_decide_eq_true (List.all_eq_true.mp h d hd)
theorem fixed_residue11 :
    ((fixed.filter (fun d=>decide (11∣d))).map (fun d=>A11/(d/11))).sum%11=6 := by decide +kernel
theorem row11 (x y z : Bool) (he : numer (actual x y z)=denom (actual x y z)) :
    x≠z := by
  have hp : Nat.Prime 11 := by decide
  have hprime : ∀ q:ℕ,q∣11 → 1<q → q<11 → False := by
    intro q hq h1 h2
    rcases (Nat.dvd_prime hp).mp hq with h|h <;> omega
  have hpos : ∀ d∈actual x y z,0<d := by
    intro d hd
    rcases List.mem_append.mp hd with hf|ho
    · exact of_decide_eq_true ((List.all_eq_true.mp (show (fixed.all fun n=>decide (0<n))=true by decide +kernel)) d hf)
    · cases x <;> cases y <;> cases z <;> simp [optional] at ho <;> omega
  have hdiv : ∀ d∈actual x y z,11^1∣d → d/11^1∣A11 := by
    intro d hd hv
    rw [pow_one] at hv ⊢
    rcases List.mem_append.mp hd with hf|ho
    · exact fixed_dvd11 d hf hv
    · have h : ((optional x y z).all fun d=>decide (11∣d → d/11∣A11))=true := by
        cases x <;> cases y <;> cases z <;> decide +kernel
      exact of_decide_eq_true (List.all_eq_true.mp h d ho) hv
  have hr := top_layer_congruence 11 0 A11 (actual x y z) (by decide) hprime hpos he hdiv
  rw [pow_one] at hr
  unfold actual at hr
  rw [List.filter_append,List.map_append,List.sum_append] at hr
  have hm := Nat.mod_eq_zero_of_dvd hr
  rw [Nat.add_mod,fixed_residue11] at hm
  cases x <;> cases y <;> cases z <;> simp [optional,A11] at hm ⊢ <;> omega
def A13 : ℕ := 108291384652342637307523625043194783482114708800
theorem fixed_dvd13 : ∀ d∈fixed, 13∣d → d/13∣A13 := by
  have h : (fixed.all fun d=>decide (13∣d → d/13∣A13))=true := by decide +kernel
  intro d hd
  exact of_decide_eq_true (List.all_eq_true.mp h d hd)
theorem fixed_residue13 :
    ((fixed.filter (fun d=>decide (13∣d))).map (fun d=>A13/(d/13))).sum%13=9 := by decide +kernel
theorem row13 (x y z : Bool) (he : numer (actual x y z)=denom (actual x y z)) :
    x≠y := by
  have hp : Nat.Prime 13 := by decide
  have hprime : ∀ q:ℕ,q∣13 → 1<q → q<13 → False := by
    intro q hq h1 h2
    rcases (Nat.dvd_prime hp).mp hq with h|h <;> omega
  have hpos : ∀ d∈actual x y z,0<d := by
    intro d hd
    rcases List.mem_append.mp hd with hf|ho
    · exact of_decide_eq_true ((List.all_eq_true.mp (show (fixed.all fun n=>decide (0<n))=true by decide +kernel)) d hf)
    · cases x <;> cases y <;> cases z <;> simp [optional] at ho <;> omega
  have hdiv : ∀ d∈actual x y z,13^1∣d → d/13^1∣A13 := by
    intro d hd hv
    rw [pow_one] at hv ⊢
    rcases List.mem_append.mp hd with hf|ho
    · exact fixed_dvd13 d hf hv
    · have h : ((optional x y z).all fun d=>decide (13∣d → d/13∣A13))=true := by
        cases x <;> cases y <;> cases z <;> decide +kernel
      exact of_decide_eq_true (List.all_eq_true.mp h d ho) hv
  have hr := top_layer_congruence 13 0 A13 (actual x y z) (by decide) hprime hpos he hdiv
  rw [pow_one] at hr
  unfold actual at hr
  rw [List.filter_append,List.map_append,List.sum_append] at hr
  have hm := Nat.mod_eq_zero_of_dvd hr
  rw [Nat.add_mod,fixed_residue13] at hm
  cases x <;> cases y <;> cases z <;> simp [optional,A13] at hm ⊢ <;> omega

theorem no_integer_sum (x y z : Bool) : numer (actual x y z)≠denom (actual x y z) := by
  intro h
  have h7 := row7 x y z h
  have h11 := row11 x y z h
  have h13 := row13 x y z h
  cases x <;> cases y <;> cases z <;> simp_all
#print axioms no_integer_sum
theorem no_unit_sum (x y z : Bool) : unitSum (actual x y z)≠1 := by
  intro h
  have hpos : ∀ d∈actual x y z,0<d := by
    intro d hd
    rcases List.mem_append.mp hd with hf|ho
    · exact of_decide_eq_true ((List.all_eq_true.mp (show (fixed.all fun n=>decide (0<n))=true by decide +kernel)) d hf)
    · cases x <;> cases y <;> cases z <;> simp [optional] at ho <;> omega
  exact no_integer_sum x y z ((unitSum_one_iff _ hpos).mp h)
def actualSorted (x y z : Bool) : List ℕ := (actual x y z).mergeSort (·≤·)
theorem sorted_exclusion (x y z : Bool) : unitSum (actualSorted x y z) ≠ 1 := by
  have hp : (actualSorted x y z).Perm (actual x y z) := List.mergeSort_perm _ _
  unfold unitSum
  rw [(hp.map _).sum_eq]
  exact no_unit_sum x y z
#print axioms sorted_exclusion
def D : ℕ := 580755891664140772157048704779405994104623835298375147821430243254786282046041761394413849672385413051040149340961667955490611222923512486562667168982571289927681392055804355539379981573095384364770458633724757572607552261227211866254707527003479880941082932280408332398952112913724106907401145543674267453544872244436120510813201545633091163898683902392767229108080484650467906302021177329810417853554937897163332499965199686779894922883023602158860852095034101964058503633186313659342795283132557740646341080717787922628025759112396932794425632292154280012044113767841612441128538397620755822307591292491151793603035098631712024765903579598814632320000
def B : ℕ := (fixed.map fun n=>D/n).sum
theorem strict_rounding_separation :
    D/858+D/1365+D/1463 < 2*(D-B) ∧
    D-B < D/1365+D/1463 := by decide +kernel
#print axioms strict_rounding_separation
end ExactOneTriangle
end Erdos287
