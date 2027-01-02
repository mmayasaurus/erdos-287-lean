import CompactPengPrimePairProgression
namespace Erdos287.CompactPole
open Set
set_option maxHeartbeats 1000000

/-- The marked affine prime form is coprime to the entire progression
modulus, even after multiplying it by the slope. -/
theorem compact_prime_residue_unit {k:ℕ} (a q:Fin k→ℕ) (W r:ℕ) (i:Fin k)
    (hA:compactSlopeConditions a W) (hr:W∣r) (hq:∀ j,q j∣a j*r+1) (hi:q i=1):
    (a i*r+1).Coprime (a i*W*(∏ j,q j)):=by
  have ha: (a i*r+1).Coprime (a i):=(compact_affine_root_coprime_slope (dvd_refl (a i*r+1))).symm
  have hW: (a i*r+1).Coprime W:=(compact_affine_root_coprime_W hr (dvd_refl (a i*r+1))).symm
  have hqcop(j:Fin k):(a i*r+1).Coprime (q j):=by
    by_cases hij:i=j
    · subst j; rw [hi]; simp
    · apply Nat.coprime_of_dvd'
      intro p hp hpi hpj
      have h1:a i*r+1≡0 [MOD p]:=Nat.modEq_zero_iff_dvd.mpr hpi
      have h2:a j*r+1≡0 [MOD p]:=Nat.modEq_zero_iff_dvd.mpr (hpj.trans (hq j))
      have hmod:a i*r≡a j*r [MOD p]:=(h1.trans h2.symm).add_right_cancel' 1
      have hrp:¬p∣r:=fun hpR=>hp.not_dvd_one ((Nat.dvd_add_iff_right (dvd_mul_of_dvd_right hpR (a i))).mpr hpi)
      have hc:a i≡a j [MOD p]:=Nat.ModEq.cancel_right_of_coprime (hp.coprime_iff_not_dvd.mpr hrp).gcd_eq_one hmod
      have hpW:=hA.2.2 i j hij p hp (Int.natCast_modEq_iff.mpr hc)
      exact (compact_prime_not_dvd_affine_of_frozen hp hpW hr hpi).elim
  exact (ha.mul_right hW).mul_right (Nat.Coprime.prod_right (fun j _=>hqcop j))

theorem compact_incompatible_pairs_zero {k:ℕ} (a:Fin k→ℕ) (W L R:ℕ) (i:Fin k)
    (d f:Fin k→ℕ) (hA:compactSlopeConditions a W)
    (hd:∀ j,Squarefree (d j)) (hf:∀ j,Squarefree (f j))
    (hbad:¬compactTupleAllowed W (d,f)):
    compactPrimePairCount a W L R i d f=0:=by
  unfold compactPrimePairCount
  apply Finset.sum_eq_zero
  intro r hr
  split_ifs with h
  · exfalso
    apply hbad
    refine ⟨fun j=>⟨hd j,hf j⟩,fun j=>?_,?_⟩
    · have hc:=compact_affine_root_coprime_W h.1 (h.2.1 j)
      exact ⟨(hc.of_dvd_right (Nat.dvd_lcm_left _ _)).symm,(hc.of_dvd_right (Nat.dvd_lcm_right _ _)).symm⟩
    · exact compact_affine_roots_disjoint a (fun j=>Nat.lcm (d j) (f j)) W r hA h.1 h.2.1
  · rfl

#print axioms compact_prime_residue_unit
#print axioms compact_incompatible_pairs_zero
end Erdos287.CompactPole
