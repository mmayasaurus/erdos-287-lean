import Cascade114Data
open scoped BigOperators
namespace BlockCascade114
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def idx211 : Fin 2→Fin 114 := ![17,66]
def row211 (x : Fin 2→Bool) : ℕ := (∑ i,if x i then (![ 60,30] : Fin 2→ℕ) i else 0)%211
def idx53 : Fin 6→Fin 114 := ![6,17,31,55,92,105]
def row53 (x : Fin 6→Bool) : ℕ := (∑ i,if x i then (![ 22,43,8,36,49,6] : Fin 6→ℕ) i else 0)%53
theorem pair_53_211 : ∃ x : Fin 6→Bool,∃ y : Fin 2→Bool,row53 x=9 ∧ row211 y=0 ∧ ∀ i j,idx53 i=idx211 j→x i=y j := by
  exact ⟨fun i=>(29:ℕ).testBit i.val,fun i=>(0:ℕ).testBit i.val,by decide +kernel,by decide +kernel,by decide +kernel⟩
#print axioms pair_53_211
def idx529 : Fin 12→Fin 114 := ![7,23,27,33,38,44,74,81,85,92,104,113]
def row529 (x : Fin 12→Bool) : ℕ := (∑ i,if x i then (![ 23,460,207,207,69,276,230,345,161,76,345,437] : Fin 12→ℕ) i else 0)%529
theorem pair_529_211 : ∃ x : Fin 12→Bool,∃ y : Fin 2→Bool,row529 x=184 ∧ row211 y=0 ∧ ∀ i j,idx529 i=idx211 j→x i=y j := by
  exact ⟨fun i=>(45:ℕ).testBit i.val,fun i=>(0:ℕ).testBit i.val,by decide +kernel,by decide +kernel,by decide +kernel⟩
#print axioms pair_529_211
theorem pair_529_53 : ∃ x : Fin 12→Bool,∃ y : Fin 6→Bool,row529 x=184 ∧ row53 y=9 ∧ ∀ i j,idx529 i=idx53 j→x i=y j := by
  exact ⟨fun i=>(45:ℕ).testBit i.val,fun i=>(47:ℕ).testBit i.val,by decide +kernel,by decide +kernel,by decide +kernel⟩
#print axioms pair_529_53

end BlockCascade114
