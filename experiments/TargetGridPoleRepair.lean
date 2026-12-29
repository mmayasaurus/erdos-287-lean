import TargetGridExact
import TargetGridNoExact
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000
def tgRepairH : Finset ℕ := insert 367 tgH
def tgRepairO : Finset ℕ := insert 152 (tgO \ {366,368,410,648})
def tgRepairA : Finset ℕ := Finset.Icc 150 730 \ (tgRepairH∪tgRepairO)
def tgRepairBase : Finset ℕ := tgRepairA \ (tgPairs.toFinset.biUnion tgU)
def tgRepairMass : ℚ := ∑ d∈tgRepairBase,(1:ℚ)/d
theorem tg_repair_omits_pole : ∀ d∈tgRepairA, ¬ 367∣d := by
  intro d hd hdiv
  obtain ⟨k,hk⟩:=hdiv
  have hb:=Finset.mem_Icc.mp (Finset.mem_sdiff.mp hd).1
  have hk1:k=1:=by omega
  have hd1:d=367:=by simpa [hk1] using hk
  exact (Finset.mem_sdiff.mp hd).2 (Finset.mem_union_left _ (by simp [tgRepairH,hd1]))
theorem tg_repair_geometry : compactGapSafe tgRepairA 150 730 := by
  have hH : ∀ n∈tgRepairH,n+1∉tgRepairH := by decide +kernel
  have ho : ∀ n∈tgRepairO,n%2=0 ∧ n-1∉tgRepairH ∧ n+1∉tgRepairH := by decide +kernel
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro d hd hM
  by_cases hh:d∈tgRepairH∪tgRepairO
  · right
    apply Finset.mem_sdiff.mpr
    refine ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩
    intro h'
    rcases Finset.mem_union.mp hh with h|h <;> rcases Finset.mem_union.mp h' with h'|h'
    · exact hH d h h'
    · have h1: d+1-1=d:=by omega
      exact (ho (d+1) h').2.1 (h1.symm ▸ h)
    · exact (ho d h).2.2 h'
    · have h1:=(ho d h).1
      have h2:=(ho (d+1) h').1
      omega
  · exact Or.inl (Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨hd,hM.le⟩,hh⟩)
theorem tg_repair_protected : ∀ d∈tgP,d∈safeEvenReserve tgP tgRepairA 150 730 := by
  have h:∀ d∈tgP,150 < d ∧ d < 730 ∧ d∉tgRepairH∪tgRepairO ∧ d-1∉tgRepairH∪tgRepairO ∧ d+1∉tgRepairH∪tgRepairO := by decide +kernel
  intro d hd
  obtain ⟨hl,hu,h0,h1,h2⟩:=h d hd
  refine Finset.mem_filter.mpr ⟨hd,hl,hu,?_,?_,?_⟩
  · exact Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,h0⟩
  · exact Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,h1⟩
  · exact Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,h2⟩
theorem tg_repair_above_same : ∀ i:Fin 80, (i.val+651∈tgRepairA) ↔ (i.val+651∈tgA) := by decide +kernel
theorem tg_repair_high : Nat.lcmUpto 730/Nat.lcmUpto 650 ∣ ∑ d∈tgRepairA,Nat.lcmUpto 730/d := by
  apply Finset.dvd_sum
  intro d hd
  have hb:=Finset.mem_Icc.mp (Finset.mem_sdiff.mp hd).1
  have hd0 : 0 < d := by omega
  have hD : d∣Nat.lcmUpto 650 := by
    by_cases h:d ≤ 650
    · exact Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hd0,h⟩)
    · have hd' : d∈tgA := by
        have he:d-651+651=d:=by omega
        have hh : (d∈tgRepairA) ↔ (d∈tgA) := by simpa only [he] using tg_repair_above_same ⟨d-651,by omega⟩
        exact hh.mp hd
      obtain ⟨hu,hv,huB,hvB,hcop,he⟩:=tg_factor_cert d (by omega) hb.2 hd'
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
#print axioms tg_repair_omits_pole
#print axioms tg_repair_geometry
#print axioms tg_repair_protected
#print axioms tg_repair_high
end Erdos287
