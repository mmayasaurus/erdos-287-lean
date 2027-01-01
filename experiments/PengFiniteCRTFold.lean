import PengFiniteEdgeUnique
namespace Erdos287
/-- An edge system's set of translations is exactly a single
progression, including nonnegative translations. -/
theorem peng_edge_translation_iff_modEq (E:Finset ℕ) (a d:ℕ→ℕ) (u v:ℕ)
    (hv:∀ i∈E,d i∣v+a i):
    (∀ i∈E,d i∣u+a i)↔u≡v [MOD E.lcm d] := by
  exact ⟨fun h=>peng_edge_translation_unique E a d u v h hv,
    fun h=>peng_edge_system_period E a d v u hv h⟩
#print axioms peng_edge_translation_iff_modEq
end Erdos287
