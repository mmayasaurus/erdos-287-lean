-- Prime-power removal and interval subtraction follow Peng SinglePrimeMoment/PairEstimate.lean.
import CompactPengActualPairError
namespace Erdos287.CompactPole
noncomputable section
open Finset
set_option maxHeartbeats 1000000
local instance (p:Prop):Decidable p:=Classical.propDecidable p

def compactThetaPrefix (q b X:ℕ):ℝ:=
  ∑ p∈Ioc 0 X,if p≡b [MOD q]∧p.Prime then Real.log p else 0

def compactThetaError (T:ℝ):ℝ:=
    (10000000000000:ℝ)*T^(31/32:ℝ)*(1+Real.log T)^2

/-- A uniform one-endpoint prime progression estimate produces exactly
the interval estimate used by the concrete weighted count. -/
theorem compact_theta_input_of_prefix (X Y:ℕ) (hXY:X≤Y)
    (hX:∀ q b:ℕ,0<q→q≤X→b.Coprime q→
      |compactThetaPrefix q b X-(X:ℝ)/q.totient|≤compactThetaError X)
    (hY:∀ q b:ℕ,0<q→q≤Y→b.Coprime q→
      |compactThetaPrefix q b Y-(Y:ℝ)/q.totient|≤compactThetaError Y):
    compactThetaBound X Y (compactThetaError X+compactThetaError Y):=by
  intro q b hq hqX hb
  have hdiff:compactThetaIoc q b X Y=compactThetaPrefix q b Y-compactThetaPrefix q b X:=by
    have ht:=Finset.sum_Ioc_consecutive (fun p:ℕ=>if p≡b [MOD q]∧p.Prime then Real.log p else 0) (Nat.zero_le X) hXY
    change compactThetaPrefix q b X+compactThetaIoc q b X Y=compactThetaPrefix q b Y at ht
    linarith
  rw [hdiff]
  calc
    _=|(compactThetaPrefix q b Y-(Y:ℝ)/q.totient)-(compactThetaPrefix q b X-(X:ℝ)/q.totient)|:=by congr 1;ring
    _≤_:= (abs_sub _ _).trans ((add_le_add (hY q b hq (hqX.trans hXY) hb) (hX q b hq hqX hb)).trans_eq (by ring))
#print axioms compact_theta_input_of_prefix
end
end Erdos287.CompactPole
