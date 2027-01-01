import PengSharedEdgeTriple
import Mathlib.Algebra.GCDMonoid.Finset
namespace Erdos287
open scoped BigOperators
/-- A valid translation is periodic with the LCM of its edge
differences, rather than the product used by a naive CRT bound. -/
theorem peng_edge_system_period (E:Finset ℕ) (a d:ℕ→ℕ) (u v:ℕ)
    (h:∀ i∈E,d i∣u+a i) (hv:v≡u [MOD E.lcm d]) :
    ∀ i∈E,d i∣v+a i := by
  intro i hi
  have hc: v≡u [MOD d i]:=hv.of_dvd (Finset.dvd_lcm hi)
  exact Nat.modEq_zero_iff_dvd.mp ((hc.add_right (a i)).trans (Nat.modEq_zero_iff_dvd.mpr (h i hi)))

theorem peng_edge_system_reduce (E:Finset ℕ) (a d:ℕ→ℕ) (u:ℕ)
    (hD:∀ i∈E,0<d i) (h:∀ i∈E,d i∣u+a i):
    ∃ v:ℕ,0<v∧v≤E.lcm d∧∀ i∈E,d i∣v+a i := by
  let L:=E.lcm d
  have hL:0<L:=Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr (fun i hi=>(hD i hi).ne'))
  let v:=if u%L=0 then L else u%L
  have hp:0<v∧v≤L:=by
    dsimp [v]
    split
    · exact ⟨hL,le_rfl⟩
    · have hh:=Nat.mod_lt u hL
      omega
  have hv:v≡u [MOD L]:=by
    unfold Nat.ModEq
    dsimp [v]
    split <;> simp_all
  exact ⟨v,hp.1,hp.2,peng_edge_system_period E a d u v h hv⟩
#print axioms peng_edge_system_period
#print axioms peng_edge_system_reduce
end Erdos287
