import PengSharedEdgeCRT
namespace Erdos287
/-- A four-label example of repeated noncoprime gaps that are
simultaneously compatible on a sparse contact graph. -/
theorem shared_edge_fixture :
  ∃ u:ℕ,0<u ∧ 6∣u+1 ∧ 6∣u+7 ∧ 12∣u+7 ∧ 18∣u+1 := by
  exact ⟨17,by decide,by decide,by decide,by decide⟩
/-- Equal gap length alone is not enough: incompatible offsets
cannot be fixed by any translation. -/
theorem shared_edge_incompatible :
  ¬∃ u:ℕ,0<u ∧ 6∣u+1 ∧ 6∣u+2 := by
  intro h
  have hh:1 ≡ 2 [MOD 6] := (peng_repeated_edge_translation 1 2 6 (by decide)).mp h
  exact (by decide : ¬(1 ≡ 2 [MOD 6])) hh
#print axioms shared_edge_fixture
#print axioms shared_edge_incompatible
end Erdos287
