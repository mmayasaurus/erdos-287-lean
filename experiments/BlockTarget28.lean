import BlockPeeling28
import BlockTargetRecovery
import Mathlib.Tactic
open scoped BigOperators
open BlockPeeling28
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def tt : ℚ := 37/1104241900013099134413682682926800
theorem reject_small_target (x : Fin 28→Bool) :
    (∑ i∈S0,if x i then a i else 0)≠tt := by
  intro he
  have hh := target_block_recover S0 G0 a W0 37 1104241900013099134413682682926800 tt 37
    x (fun _=>false) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    decode0 (by decide +kernel) he (by decide +kernel)
  have hr := hh.2
  have hs : S0\G0=S1 := by decide +kernel
  rw [hs] at hr
  have hz : (∑ i∈G0,if (fun _ : Fin 28=>false) i then a i else 0)=0 := by simp
  rw [hz,sub_zero] at hr
  have hm := target_block_necessary S1 G1 a W1 79 29844375676029706335504937376400 tt 1 x
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hr
  have hbad : ∀ u v : Bool,((if u then W1 2 else 0)+(if v then W1 24 else 0))%79 ≠ 1 := by decide +kernel
  apply hbad (x 2) (x 24)
  unfold blockResidue at hm
  simpa (disch := decide) [G1] using hm
#print axioms reject_small_target
