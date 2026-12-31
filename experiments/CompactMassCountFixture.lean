import CompactMassCountSearch
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
def massCountD : List ℕ := (List.range 57).map (fun i=>33+2*i)
def massCountF : List ℕ :=
  [36,40,42,44,48,52,56,60,66,70,72,78,80,84,88,90,104,110,112,120,126,130,132,134,136,138,140,142,144]
def massCountE : ℕ := 4164090077319143230070339136140045075852921948800740078822000
def massCountTarget : ℕ := massCountE-(massCountD.map (fun x=>massCountE/x)).sum

theorem mass_count_no13 :
    ¬∃ U:List ℕ,U.Sublist massCountF ∧ U.length=13 ∧
      (U.map (fun x=>massCountE/x)).sum=massCountTarget := by
  rintro ⟨U,hU,hk,he⟩
  have hb:=countMassSearch_complete (fun x=>massCountE/x) massCountTarget massCountF U
    (by decide +kernel) hU he
  rw [hk] at hb
  have hn:countMassSearch (fun x=>massCountE/x) massCountTarget massCountF 13=false:=by
    decide +kernel
  rw [hn] at hb
  contradiction

theorem mass_count_denominators :
    ∀ x∈massCountD++massCountF,0<x ∧ x∣massCountE := by decide +kernel

#print axioms mass_count_no13
#print axioms mass_count_denominators
end Erdos287
