import TargetGridData
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def tgFactor (d:ℕ) : ℕ := ([3,4,1,2,5,16,9,2,1,3,1,2,3,8,5,2,23,4,3,2,11,3,1,2,25,4,1,2,7,5,3,2,1,4,5,2,3,16,13,2,1,4,7,2,5,3,17,2,3,4,1,2,19,11,3,2,7,3,1,2,9,8,23,2,5,4,3,2,1,5,7,2,3,4,25,2,1,7,1,2] : List ℕ)[d-651]?.getD 1
theorem tg_factor_cert (d:ℕ) (hd:650 < d) (hM:d ≤ 730) (hA:d∈tgA) :
    0 < tgFactor d ∧ 0 < d/tgFactor d ∧ tgFactor d ≤ 650 ∧ d/tgFactor d ≤ 650 ∧
      (tgFactor d).Coprime (d/tgFactor d) ∧ tgFactor d*(d/tgFactor d)=d := by
  have h : ∀ i:Fin 80, i.val+651 ∉ (tgH∪tgO) →
    let n:=i.val+651
    let u:=tgFactor n
    let v:=n/u
    0 < u ∧ 0 < v ∧ u ≤ 650 ∧ v ≤ 650 ∧ u.Coprime v ∧ u*v=n := by decide +kernel
  have hh:=h ⟨d-651,by omega⟩
  have he:d-651+651=d:=by omega
  have hm := (Finset.mem_sdiff.mp hA).2
  rw [←he] at hm
  simpa [he] using hh hm

theorem tg_high : Nat.lcmUpto 730/Nat.lcmUpto 650 ∣ ∑ d∈tgA,Nat.lcmUpto 730/d := by
  apply Finset.dvd_sum
  intro d hd
  have hb : d∈Finset.Icc 150 730 := (Finset.mem_sdiff.mp hd).1
  have hd0 : 0 < d := by have h:150 ≤ d:=(Finset.mem_Icc.mp hb).1; omega
  have hM := (Finset.mem_Icc.mp hb).2
  have hD : d∣Nat.lcmUpto 650 := by
    by_cases h:d ≤ 650
    · exact Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hd0,h⟩)
    · obtain ⟨hu,hv,huB,hvB,hcop,he⟩:=tg_factor_cert d (by omega) hM hd
      have h1:tgFactor d∣Nat.lcmUpto 650:=Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hu,huB⟩)
      have h2:d/tgFactor d∣Nat.lcmUpto 650:=Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hv,hvB⟩)
      rw [←he]
      exact hcop.mul_dvd_of_dvd_of_dvd h1 h2
  have hdiv:=Nat.lcmUpto_dvd_lcmUpto (show 650 ≤ 730 by decide)
  obtain ⟨k,hk⟩:=hD
  let L:=Nat.lcmUpto 730
  let Q:=Nat.lcmUpto 650
  have hEq:L=(L/Q*k)*d:=by
    calc
      L = (L/Q)*Q := (Nat.div_mul_cancel hdiv).symm
      _ = (L/Q)*(d*k) := by exact congrArg (fun a=>L/Q*a) hk
      _ = _ := by ring
  change L/Q∣L/d
  conv_rhs => rw [hEq]
  rw [Nat.mul_div_cancel _ hd0]
  exact dvd_mul_right _ _

#print axioms tg_high
end Erdos287
