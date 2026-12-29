import LargeMixedPacketData
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem lb_geometry : compactGapSafe lbA 200 1400 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro d hd hM
  let H : Finset ℕ := {1201,1213,1217,1223,1229,1231,1237,1249,1259,1277,1279,1283,1289,1291,1297,1301,1303,1307,1319,1321,1327,1331,1361,1367,1369,1373,1381,1399}
  have hno : ∀ n∈H,n+1∉H := by decide +kernel
  by_cases hdH:d∈H
  · right
    have hn:=hno d hdH
    change d+1∈Finset.Icc 200 1400\H
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,hn⟩
  · left
    change d∈Finset.Icc 200 1400\H
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨hd,hM.le⟩,hdH⟩

#print axioms lb_geometry
end Erdos287
