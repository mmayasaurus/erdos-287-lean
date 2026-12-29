import LargeMixedPacketData
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def lbFactor (d:ℕ) : ℕ := ([1,2,3,4,5,2,17,8,3,2,7,3,1,2,5,19,1,2,23,4,3,2,1,8,25,2,3,4,1,2,1,7,9,2,5,3,1,2,3,5,17,2,11,4,3,2,29,3,1,2,9,4,7,2,5,8,3,2,1,4,13,2,3,16,5,2,7,4,27,2,31,3,19,2,3,4,1,2,1,5,3,2,1,3,5,2,9,7,1,2,1,4,3,2,5,16,1,2,3,4,1,2,1,8,5,2,1,3,7,2,3,32,13,2,5,4,3,2,1,3,1,2,27,4,25,2,1,16,3,2,1,4,31,2,3,8,7,2,13,4,9,2,17,3,5,2,3,4,19,2,7,8,3,2,5,3,23,2,9,5,1,2,29,4,3,2,1,8,1,2,3,4,1,2,11,32,17,2,7,3,1,2,3,8,5,2,19,4,3,2,13,3,7,2,5,4,11,2,1,7] : List ℕ)[d-1201]?.getD 1
theorem lb_factor_cert (d:ℕ) (hd:1200 < d) (hM:d ≤ 1400) (hA:d∈lbA) :
    0 < lbFactor d ∧ 0 < d/lbFactor d ∧ lbFactor d ≤ 1200 ∧ d/lbFactor d ≤ 1200 ∧
      (lbFactor d).Coprime (d/lbFactor d) ∧ lbFactor d*(d/lbFactor d)=d := by
  have h : ∀ i:Fin 200, i.val+1201 ∉ ({1201,1213,1217,1223,1229,1231,1237,1249,1259,1277,1279,1283,1289,1291,1297,1301,1303,1307,1319,1321,1327,1331,1361,1367,1369,1373,1381,1399}:Finset ℕ) →
    let n:=i.val+1201
    let u:=lbFactor n
    let v:=n/u
    0 < u ∧ 0 < v ∧ u ≤ 1200 ∧ v ≤ 1200 ∧ u.Coprime v ∧ u*v=n := by decide +kernel
  have hh:=h ⟨d-1201,by omega⟩
  have he:d-1201+1201=d:=by omega
  have hm := (Finset.mem_sdiff.mp hA).2
  rw [←he] at hm
  simpa [he] using hh hm

theorem lb_high : Nat.lcmUpto 1400/Nat.lcmUpto 1200 ∣ ∑ d∈lbA,Nat.lcmUpto 1400/d := by
  apply Finset.dvd_sum
  intro d hd
  have hb : d∈Finset.Icc 200 1400 := (Finset.mem_sdiff.mp hd).1
  have hd0 : 0 < d := by have h:200 ≤ d:=(Finset.mem_Icc.mp hb).1; omega
  have hM := (Finset.mem_Icc.mp hb).2
  have hD : d∣Nat.lcmUpto 1200 := by
    by_cases h:d ≤ 1200
    · exact Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hd0,h⟩)
    · obtain ⟨hu,hv,huB,hvB,hcop,he⟩:=lb_factor_cert d (by omega) hM hd
      have h1:lbFactor d∣Nat.lcmUpto 1200:=Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hu,huB⟩)
      have h2:d/lbFactor d∣Nat.lcmUpto 1200:=Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hv,hvB⟩)
      rw [←he]
      exact hcop.mul_dvd_of_dvd_of_dvd h1 h2
  have hdiv:=Nat.lcmUpto_dvd_lcmUpto (show 1200 ≤ 1400 by decide)
  obtain ⟨k,hk⟩:=hD
  let L:=Nat.lcmUpto 1400
  let Q:=Nat.lcmUpto 1200
  have hEq:L=(L/Q*k)*d:=by
    calc
      L = (L/Q)*Q := (Nat.div_mul_cancel hdiv).symm
      _ = (L/Q)*(d*k) := by exact congrArg (fun a=>L/Q*a) hk
      _ = _ := by ring
  change L/Q∣L/d
  conv_rhs => rw [hEq]
  rw [Nat.mul_div_cancel _ hd0]
  exact dvd_mul_right _ _

#print axioms lb_high
end Erdos287
