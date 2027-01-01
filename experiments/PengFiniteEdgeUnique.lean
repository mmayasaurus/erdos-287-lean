import PengFiniteEdgeCRTExact
namespace Erdos287
/-- Every pair of compatible translations is congruent modulo
the entire LCM. Thus a finite CRT system has one exact residue
class rather than merely an upper bound on witness size. -/
theorem peng_edge_translation_unique (E:Finset ℕ) (a d:ℕ→ℕ) (u v:ℕ)
    (hu:∀ i∈E,d i∣u+a i) (hv:∀ i∈E,d i∣v+a i):
    u≡v [MOD E.lcm d] := by
  apply peng_finset_modEq_lcm
  intro i hi
  have h1:=Nat.modEq_zero_iff_dvd.mpr (hu i hi)
  have h2:=Nat.modEq_zero_iff_dvd.mpr (hv i hi)
  have he:u+a i≡v+a i [MOD d i]:=h1.trans h2.symm
  exact Nat.ModEq.add_right_cancel' (a i) he

theorem peng_edge_translation_bounded_unique (E:Finset ℕ) (a d:ℕ→ℕ) (u v:ℕ)
    (hu0:0<u) (hv0:0<v) (huL:u≤E.lcm d) (hvL:v≤E.lcm d)
    (hu:∀ i∈E,d i∣u+a i) (hv:∀ i∈E,d i∣v+a i):u=v := by
  have h:=peng_edge_translation_unique E a d u v hu hv
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt|hlt
  · have hd: E.lcm d∣v-u:=(Nat.modEq_iff_dvd' hlt.le).mp h
    have hpos:0<v-u:=by omega
    have hge:=Nat.le_of_dvd hpos hd
    omega
  · have hd:E.lcm d∣u-v:=(Nat.modEq_iff_dvd' hlt.le).mp h.symm
    have hpos:0<u-v:=by omega
    have hge:=Nat.le_of_dvd hpos hd
    omega
#print axioms peng_edge_translation_unique
#print axioms peng_edge_translation_bounded_unique
end Erdos287
