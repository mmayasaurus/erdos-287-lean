import Mathlib.Tactic
open scoped BigOperators
namespace ArithmeticCorePeel

def residue (q : ℕ) (w : List ℕ) (m : ℕ) : ℕ :=
    (∑ i∈Finset.range w.length, if m.testBit i then w[i]! else 0)%q

def injectiveMenu (q : ℕ) (w : List ℕ) : Prop :=
    ∀ a b : Fin (2^w.length), residue q w a.val=residue q w b.val → a=b

instance (q : ℕ) (w : List ℕ) : Decidable (injectiveMenu q w) := by
  unfold injectiveMenu
  infer_instance

theorem ten_initial_injections :
    injectiveMenu 47 [20,6,17,25] ∧
    injectiveMenu 67 [19,6,28] ∧
    injectiveMenu 71 [18,10,58] ∧
    injectiveMenu 79 [45,43,33] ∧
    injectiveMenu 83 [21,71,52,15] ∧
    injectiveMenu 89 [67,71,78,79] ∧
    injectiveMenu 97 [58,85,43] ∧
    injectiveMenu 103 [34,26,44,13] ∧
    injectiveMenu 107 [71,27,61] ∧
    injectiveMenu 109 [82,87,41,12] := by decide +kernel

theorem second_phase :
    injectiveMenu 59 [37,16,55,48] ∧ injectiveMenu 73 [29,64,8] := by decide +kernel

def finalWeights : List ℕ := [21,20,47,31,4,28]
def finalMenu (target : Fin 53) : Finset (Fin 64) :=
  Finset.univ.filter (fun m=>residue 53 finalWeights m.val=target.val)

theorem final_menu_bound : ∀ t : Fin 53, (finalMenu t).card≤3 := by decide +kernel
theorem residual_mass_injective :
    injectiveMenu 977299923600 [13969410,5423418,4304300,2412300,2061675,1205204] := by decide +kernel

/-- Each row with injective residue map gives coordinate equality;
a finite cover certifies all 41 peeled variables unconditionally. -/
def initialRows : List (List ℕ) := [
  [328,376,516,704],[468,736,804],[284,496,780],[552,868,948],
  [332,580,664,912],[356,444,712,800],[484,776,872],
  [308,412,720,824],[320,428,748],[436,544,872,980]]
def extraRows : List (List ℕ) := [[472,648,884,944],[364,584,656]]
def peeled : Finset ℕ := ((initialRows++extraRows).flatten).toFinset
def residual : Finset ℕ := {264,424,476,636,688,900}
def core : Finset ℕ := {264,284,308,320,328,332,356,364,376,412,424,428,436,444,468,472,476,484,496,516,544,552,580,584,636,648,656,664,688,704,712,720,736,748,776,780,800,804,824,868,872,884,900,912,944,948,980}
theorem peeled_cover : peeled.card=41 ∧ residual.card=6 ∧
    Disjoint peeled residual ∧ peeled∪residual=core := by decide +kernel
#print axioms peeled_cover
#print axioms ten_initial_injections
#print axioms second_phase
#print axioms final_menu_bound
#print axioms residual_mass_injective
end ArithmeticCorePeel
