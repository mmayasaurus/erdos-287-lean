import CrootHighRowGridUnion
import HighRowMassTarget
namespace Erdos287
open scoped BigOperators
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def crootHighFixtureRows : Finset ℕ := {41,47,59}
def crootHighFixture (p:ℕ):Finset ℕ :=
  if p=41 then {287,369,451,697}
  else if p=47 then {235,329,423,705,893}
  else if p=59 then {295,649,885} else ∅
def crootHighFixtureDeleted : Finset ℕ := crootHighFixtureRows.biUnion crootHighFixture
def crootHighFixtureStart : Finset ℕ := Finset.Icc 224 900
def crootHighFixtureGrid : ℕ := Nat.lcmUpto 21
/-- These three disjoint actual high-prime rows have individually
neutral deletion mass on the small grid. The whole deletion respects
gap geometry and remains on the same grid. -/
theorem croot_high_fixture_mass :
    crootMass (crootHighFixture 41)=116/11781 ∧
    crootMass (crootHighFixture 47)=73/5985 ∧
    crootMass (crootHighFixture 59)=1/165:=by decide +kernel
theorem croot_high_fixture_small_grid :
    (crootMass crootHighFixtureDeleted).den∣crootHighFixtureGrid:=by
  apply croot_disjoint_union_grid
  · exact croot_high_rows_disjoint crootHighFixtureRows crootHighFixture 900 (by decide +kernel) (by decide +kernel)
  · decide +kernel
theorem croot_high_fixture_gap :
    gapSafe (crootHighFixtureStart\crootHighFixtureDeleted) 224 900:=by
  apply croot_protected_union_deletion crootHighFixtureStart crootHighFixtureDeleted 224 900
  · refine ⟨by decide,by decide,?_⟩
    intro n hn hm
    exact Or.inl (Finset.mem_Icc.mpr ⟨hn,hm.le⟩)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact croot_parity_row_union_guards crootHighFixtureStart crootHighFixtureRows crootHighFixture 224 900 1 (by decide +kernel) (by decide +kernel)
theorem croot_high_fixture_transfer :
    (crootMass crootHighFixtureStart-crootMass (crootHighFixtureStart\crootHighFixtureDeleted)).den∣crootHighFixtureGrid:=by
  have h:crootHighFixtureDeleted⊆crootHighFixtureStart:=by decide +kernel
  have he:crootMass (crootHighFixtureStart\crootHighFixtureDeleted)=
      crootMass crootHighFixtureStart-crootMass crootHighFixtureDeleted:=
    croot_protected_union_mass crootHighFixtureStart crootHighFixtureDeleted h
  rw [he,sub_sub_cancel]
  exact croot_high_fixture_small_grid
#print axioms croot_high_fixture_mass
#print axioms croot_high_fixture_small_grid
#print axioms croot_high_fixture_gap
#print axioms croot_high_fixture_transfer
end
end Erdos287
