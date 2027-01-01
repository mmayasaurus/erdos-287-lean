import CrootGridUnion
import ProtectedPacketFixture
namespace Erdos287
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def crossRowA : Finset ℕ := {232,248,290,348,406,496}
def crossRowB : Finset ℕ := {186,232,310,406,464,620}
def crossRowTrim (D:Finset ℕ):Finset ℕ := mrA\D
theorem cross_row_packet_disjoint :
    Disjoint crossRowA ppP ∧ Disjoint crossRowB ppP ∧
    (∀ d∈ppP,¬29∣d ∧ ¬31∣d):=by decide +kernel
theorem cross_row_mass_equal :
    crootMass crossRowA=997/52080 ∧ crootMass crossRowB=997/52080 ∧
    crossRowA.card=6 ∧ crossRowB.card=6 ∧ crossRowA≠crossRowB:=by decide +kernel
theorem cross_row_compensation :
    crootMass (crossRowA.filter (fun d=>29∣d))-
      crootMass (crossRowB.filter (fun d=>29∣d))=207669/49840560 ∧
    crootMass (crossRowA.filter (fun d=>31∣d))-
      crootMass (crossRowB.filter (fun d=>31∣d))= -(207669/49840560):=by decide +kernel
theorem cross_row_trim_geometry (D:Finset ℕ) (h:D=crossRowA∨D=crossRowB):
    gapSafe (crossRowTrim D) 100 730 ∧
    crootMass (crossRowTrim D)=crootMass mrA-997/52080:=by
  have hsub:D⊆mrA:=by rcases h with rfl|rfl <;> decide +kernel
  have hgeo:∀ n∈D,100<n∧n<730∧n-1∈mrA\D∧n+1∈mrA\D:=by
    rcases h with rfl|rfl <;> decide +kernel
  have hg:gapSafe mrA 100 730:=mr_geometry
  refine ⟨croot_protected_union_deletion mrA D 100 730 hg hsub
      (fun hn=>lt_irrefl _ (hgeo 100 hn).1) (fun hn=>lt_irrefl _ (hgeo 730 hn).2.1) hgeo,?_⟩
  have he:crootMass (crossRowTrim D)=crootMass mrA-crootMass D:=
    croot_protected_union_mass mrA D hsub
  rw [he]
  rcases h with rfl|rfl
  · rw [cross_row_mass_equal.1]
  · rw [cross_row_mass_equal.2.1]
/-- The actual scaled numerators clear both prime constraints.
29² and 31² exceed the endpoint, so these are the only digits. -/
theorem cross_row_trim_digits :
    29∣(∑ d∈crossRowTrim crossRowA,Nat.lcmUpto 730/d) ∧
    31∣(∑ d∈crossRowTrim crossRowA,Nat.lcmUpto 730/d) ∧
    29∣(∑ d∈crossRowTrim crossRowB,Nat.lcmUpto 730/d) ∧
    31∣(∑ d∈crossRowTrim crossRowB,Nat.lcmUpto 730/d):=by decide +kernel
theorem cross_row_trim_high :
    Nat.lcmUpto 730/Nat.lcmUpto 650 ∣ ∑ d∈crossRowTrim crossRowA,Nat.lcmUpto 730/d ∧
    Nat.lcmUpto 730/Nat.lcmUpto 650 ∣ ∑ d∈crossRowTrim crossRowB,Nat.lcmUpto 730/d:=by decide +kernel
#print axioms cross_row_packet_disjoint
#print axioms cross_row_mass_equal
#print axioms cross_row_compensation
#print axioms cross_row_trim_geometry
#print axioms cross_row_trim_digits
#print axioms cross_row_trim_high
end
end Erdos287
