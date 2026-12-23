module
public import SizeClassLift
@[expose] public section
namespace Erdos287
/-- Exact mass of all size-five subsets of 1..8 that satisfy the
modulo-31 row equation. Clearing by 840 is legitimate since 31∤840.
The weighted numerator list retains cardinality as well. -/
def row31mass : List Nat := (List.range' 1 8).map (840/·)
def allowed5 : List (Nat×Nat) := (subsetSumSize row31mass).filter (fun x=>x.1%31==0 && x.2==5)
theorem row31_size5_mass : allowed5=[(1023,5)] := by decide +kernel
theorem row31_size5_forces_mass (x : Nat×Nat) (hx : x∈subsetSumSize row31mass)
    (hr : x.1%31=0) (hs : x.2=5) : x.1=1023 := by
  have h : x∈allowed5 := by
    apply List.mem_filter.mpr
    exact ⟨hx,by simp [hr,hs]⟩
  rw [row31_size5_mass] at h
  simpa using congrArg Prod.fst (List.mem_singleton.mp h)
#print axioms row31_size5_forces_mass
end Erdos287
