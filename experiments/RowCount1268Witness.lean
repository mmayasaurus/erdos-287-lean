import RowCount1268
open scoped BigOperators
namespace Erdos287

-- Explicit phase-3 and phase-4 lists with total cardinality31,
-- on opposite sides of one; both prime-13 row conditions pass.
def c1268Low4:Finset ℕ:={12,13,15,17,19,21,23,25,26,28,30,32,34,36,38,40,42,44,46,48,50,52,54,56,58,60,62,64,65,66,68}
def c1268High4:Finset ℕ:={12,13,14,16,18,20,22,24,26,28,30,32,34,36,38,40,42,44,46,48,50,52,54,56,58,60,62,63,65,66,68}
def c1268WeakStep:ℤ:=509363434930909
theorem c1268_phase4_bracket:
    c1268Num c1268Low4≤c1268D ∧ (c1268D:ℤ)≤c1268Num c1268High4∧
    c1268Low4.card=31∧c1268High4.card=31∧
    c1268Low4∩c1268Row=c1268Row4∧c1268High4∩c1268Row=c1268Row4∧
    (∀ n∈Finset.Ico 12 68,n∈c1268Low4∨n+1∈c1268Low4)∧
    (∀ n∈Finset.Ico 12 68,n∈c1268High4∨n+1∈c1268High4)∧
    c1268WeakStep∣(c1268D:ℤ)-c1268Num c1268Low4 ∧
    ¬c1268G∣(c1268D:ℤ)-c1268Num c1268Low4:=by decide +kernel
theorem c1268_phase3_step_strict:
    c1268G3=2*c1268WeakStep ∧
    c1268WeakStep∣(c1268D:ℤ)-c1268Num c1268A3 ∧
    ¬c1268G3∣(c1268D:ℤ)-c1268Num c1268A3:=by decide +kernel

#print axioms c1268_phase4_bracket
#print axioms c1268_phase3_step_strict
end Erdos287
