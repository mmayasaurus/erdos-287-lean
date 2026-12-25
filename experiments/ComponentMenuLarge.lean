module
public import ComponentMenuFixture
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def menu17 (m : ℕ) : ℕ := menuNumerator [120120,102960,90090,80080,72072,65520,60060,55440,51480,48048,45045] m
def menu19 (m : ℕ) : ℕ := menuNumerator [120120,102960,90090,80080,72072,65520,60060,55440,51480] m

def menu19Values : List ℕ := [0, 8008, 8190, 8580, 9240, 12480, 12870, 13530, 16000, 16198, 16588, 16770, 17248, 17430, 17820, 18018, 18288, 20488, 20878, 21060, 21538, 22110, 24778, 25438, 25828, 26010, 29068, 30118, 34018]

theorem menu19Values_cover : ∀ m : Fin 512,menu19 m%19=0→menu19 m/19∈menu19Values := by decide +kernel

/-- Independent menus hit the target, but the first row must use mask 983.
The other row must therefore use its unique companion, mask 379. -/
theorem menu17_target_mask :
    ∀ m : Fin 2048, menu17 m%17=0→menu17 m/17≤64378→
      64378-menu17 m/17∈menu19Values→m.val=983 := by decide +kernel

theorem menu19_target_mask :
    ∀ n : Fin 512,menu19 n%19=0→menu19 n/19=29068→n.val=379 := by decide +kernel

theorem menu17_19_conflict (m : Fin 2048) (n : Fin 512)
    (ha : menu17 m%17=0) (hb : menu19 n%19=0)
    (ht : menu17 m/17+menu19 n/19=64378) :
    (m.val.testBit 3=false∧n.val.testBit 2=false) ∨
    (m.val.testBit 4=false∧n.val.testBit 3=false) := by
  have he : 64378-menu17 m/17=menu19 n/19 := by omega
  have hm := menu17_target_mask m ha (by omega) (by rw [he];exact menu19Values_cover n hb)
  have hma : menu17 m=menu17 983 := by rw [hm]
  have hv : menu17 983/17=35310 := by decide +kernel
  have hn := menu19_target_mask n hb (by rw [hma,hv] at ht; omega)
  rw [hm,hn]
  decide +kernel

theorem menu17_19_independent_witness :
    menu17 983%17=0 ∧ menu19 379%19=0 ∧ menu17 983/17+menu19 379/19=64378 := by decide +kernel
#print axioms menu17_target_mask
#print axioms menu19_target_mask
#print axioms menu17_19_conflict
#print axioms menu17_19_independent_witness
end Erdos287
