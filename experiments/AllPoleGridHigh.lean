import AllPoleGridData
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def apFactor (d:ℕ) : ℕ := ([2,1,16,9,2,7,3,1,2,3,8,13,2,1,4,3,2,1,3,5,2,9,4,1,2,17,8,3,2,5,4,1,2,3,16,1,2,13,4,5,2,11,3,1,2,3,4,7,2,5,13,3,2,1,3,1,2,9,8,17,2,7,4,3,2,1,16,1,2,3,4,19,2,1,5,9,2,1,3,5,2,3,7,1,2,11,4,3,2,5,3,1,2,17,4,1,2,1,16,3,2,1,4,7,2,3,8,11,2,19,4,9,2,1,3,13,2,3,4,5,2,1,8,3,2,1,3,17,2,5,16,7,2,1,4,3,2,1,7,5,2,3,4,1,2,7,1,19,2,5,3,11,2,3,5,1,2,1,4,3,2,17,3,1,2,9,4,13,2,5,8,3,2,11,4,1,2,3,17,5,2,1,4,9,2,19,3,7,2,3,4,1,2,13,5,3,2,1,3,5,2,7,8,1,2,1,4,3,2,23,9,1,2,3,4,7,2,11,8,5,2,1,3,19,2,3,16,1,2,5,4,3,2,1,3,1,2,9,4,5,2,1,19,3,2,13,4,1,2,3,7,1,2,1,4,23,2,7,3,1,2,3,4,17,2,1,8,3,2,5,3,13,2,9,5,1,2,1,4,3,2,1,8,11,2,3,4,1,2,5,16,9,2,1,3,1,2,3,8,5,2,23,4,3,2,11,3,1,2,25,4,1,2,7,5,3,2,1,4,5,2,3,16,13,2,1,4,7,2,5,3,17,2,3,4,1,2,19,11,3,2,7,3,1,2,9,8,23,2,5,4,3,2,1,5,7,2,3,4,25,2,1,7,1,2] : List ℕ)[d-366]?.getD 1
theorem ap_factor_cert (d:ℕ) (hd:365 < d) (hM:d ≤ 730) (hA:d∈apA) :
    0 < apFactor d ∧ 0 < d/apFactor d ∧ apFactor d ≤ 365 ∧ d/apFactor d ≤ 365 ∧
      (apFactor d).Coprime (d/apFactor d) ∧ apFactor d*(d/apFactor d)=d := by
  have h : ∀ i:Fin 365, i.val+366 ∉ (apH∪apO) →
    let n:=i.val+366
    let u:=apFactor n
    let v:=n/u
    0 < u ∧ 0 < v ∧ u ≤ 365 ∧ v ≤ 365 ∧ u.Coprime v ∧ u*v=n := by decide +kernel
  have hh:=h ⟨d-366,by omega⟩
  have he:d-366+366=d:=by omega
  have hm := (Finset.mem_sdiff.mp hA).2
  rw [←he] at hm
  simpa [he] using hh hm

theorem ap_high : Nat.lcmUpto 730/Nat.lcmUpto 365 ∣ ∑ d∈apA,Nat.lcmUpto 730/d := by
  apply Finset.dvd_sum
  intro d hd
  have hb : d∈Finset.Icc 150 730 := (Finset.mem_sdiff.mp hd).1
  have hd0 : 0 < d := by have h:150 ≤ d:=(Finset.mem_Icc.mp hb).1; omega
  have hM := (Finset.mem_Icc.mp hb).2
  have hD : d∣Nat.lcmUpto 365 := by
    by_cases h:d ≤ 365
    · exact Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hd0,h⟩)
    · obtain ⟨hu,hv,huB,hvB,hcop,he⟩:=ap_factor_cert d (by omega) hM hd
      have h1:apFactor d∣Nat.lcmUpto 365:=Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hu,huB⟩)
      have h2:d/apFactor d∣Nat.lcmUpto 365:=Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hv,hvB⟩)
      rw [←he]
      exact hcop.mul_dvd_of_dvd_of_dvd h1 h2
  have hdiv:=Nat.lcmUpto_dvd_lcmUpto (show 365 ≤ 730 by decide)
  obtain ⟨k,hk⟩:=hD
  let L:=Nat.lcmUpto 730
  let Q:=Nat.lcmUpto 365
  have hEq:L=(L/Q*k)*d:=by
    calc
      L = (L/Q)*Q := (Nat.div_mul_cancel hdiv).symm
      _ = (L/Q)*(d*k) := by exact congrArg (fun a=>L/Q*a) hk
      _ = _ := by ring
  change L/Q∣L/d
  conv_rhs => rw [hEq]
  rw [Nat.mul_div_cancel _ hd0]
  exact dvd_mul_right _ _

#print axioms ap_high
end Erdos287
