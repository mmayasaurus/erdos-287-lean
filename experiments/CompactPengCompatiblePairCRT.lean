import CompactPengAffineCRT
namespace Erdos287.CompactPole
open Set
set_option maxHeartbeats 1000000

/-- The frozen modulus contains the prime divisors of slopes and slope
differences. Thus simultaneous affine divisibility forbids shared prime
factors between distinct coordinates. -/
def compactSlopeConditions {k:ℕ} (a:Fin k→ℕ) (W:ℕ):Prop:=
  (∀ i,0<a i) ∧ (∀ (i:Fin k) (p:ℕ), p.Prime→p∣a i→p∣W) ∧
  (∀ (i j:Fin k),i≠j→∀ p:ℕ,p.Prime→(a i:ℤ)≡a j [ZMOD p]→p∣W)

theorem compact_prime_not_dvd_affine_of_frozen {a W r p:ℕ}
    (hp:p.Prime) (hpW:p∣W) (hr:W∣r):¬p∣a*r+1:=by
  intro hd
  have hprod:p∣a*r:=dvd_mul_of_dvd_right (hpW.trans hr) _
  exact hp.not_dvd_one ((Nat.dvd_add_iff_right hprod).mpr hd)

theorem compact_affine_root_coprime_W {a W r q:ℕ} (hr:W∣r) (hq:q∣a*r+1):
    W.Coprime q:=by
  apply Nat.coprime_of_dvd'
  intro p hp hpW hpq
  exact (compact_prime_not_dvd_affine_of_frozen hp hpW hr (hpq.trans hq)).elim

theorem compact_affine_root_coprime_slope {a r q:ℕ} (hq:q∣a*r+1):
    a.Coprime q:=by
  apply Nat.coprime_of_dvd'
  intro p hp hpa hpq
  have hprod:p∣a*r:=dvd_mul_of_dvd_left hpa _
  exact (hp.not_dvd_one ((Nat.dvd_add_iff_right hprod).mpr (hpq.trans hq))).elim

theorem compact_affine_roots_disjoint {k:ℕ} (a q:Fin k→ℕ) (W r:ℕ)
    (hA:compactSlopeConditions a W) (hr:W∣r) (hq:∀ j,q j∣a j*r+1):
    Pairwise (fun i j=>(q i).Coprime (q j)):=by
  intro i j hij
  apply Nat.coprime_of_dvd'
  intro p hp hpi hpj
  have h1:p∣a i*r+1:=hpi.trans (hq i)
  have h2:p∣a j*r+1:=hpj.trans (hq j)
  have h1mod:a i*r+1≡0 [MOD p]:=Nat.modEq_zero_iff_dvd.mpr h1
  have h2mod:a j*r+1≡0 [MOD p]:=Nat.modEq_zero_iff_dvd.mpr h2
  have hmod:a i*r≡a j*r [MOD p]:=(h1mod.trans h2mod.symm).add_right_cancel' 1
  have hrp:¬p∣r:=by
    intro hpR
    exact hp.not_dvd_one ((Nat.dvd_add_iff_right (dvd_mul_of_dvd_right hpR (a i))).mpr h1)
  have hcop:r.Coprime p:=(hp.coprime_iff_not_dvd.mpr hrp).symm
  have hc: a i≡a j [MOD p]:=Nat.ModEq.cancel_right_of_coprime hcop.symm.gcd_eq_one hmod
  have hpW:p∣W := by
    exact hA.2.2 i j hij p hp (Int.natCast_modEq_iff.mpr hc)
  exact (compact_prime_not_dvd_affine_of_frozen hp hpW hr h1).elim

theorem compact_cons_coprime {k:ℕ} (q:Fin k→ℕ) (W:ℕ)
    (hW:∀ j,W.Coprime (q j)) (hq:Pairwise (fun i j=>(q i).Coprime (q j))):
    CompactCoprimeModuli W q:=by
  intro i j hij
  revert hij
  refine Fin.cases ?_ (fun i=>?_) i
  · refine Fin.cases ?_ (fun j _=>hW j) j
    intro h; exact False.elim (h rfl)
  · refine Fin.cases (fun _=>(hW i).symm) (fun j h=>hq (fun he=>h (congrArg Fin.succ he))) j

theorem compact_compatible_pair_residue {k:ℕ} (a:Fin k→ℕ) (W:ℕ) (hW:0<W)
    (hA:compactSlopeConditions a W) (d:(Fin k→ℕ)×(Fin k→ℕ)) (hd:compactTupleAllowed W d):
    ∃ r:ℕ,∀ n:ℕ,(W∣n ∧ ∀ j,Nat.lcm (d.1 j) (d.2 j)∣a j*n+1)↔
      n≡r [MOD (W*∏ j,Nat.lcm (d.1 j) (d.2 j))] :=by
  let q:Fin k→ℕ:=fun j=>Nat.lcm (d.1 j) (d.2 j)
  have hWj(i:Fin k):W.Coprime (q i):=
    Nat.Coprime.of_dvd_right (Nat.lcm_dvd_mul _ _) ((hd.2.1 i).1.symm.mul_right (hd.2.1 i).2.symm)
  have ha(i:Fin k):(a i).Coprime (q i):=by
    apply Nat.coprime_of_dvd'
    intro p hp hpa hpq
    exact (hWj i).gcd_eq_one ▸ Nat.dvd_gcd (hA.2.1 i p hp hpa) hpq
  exact compact_nat_affine_crt a q W hW (fun i=>Nat.lcm_pos (Nat.pos_of_ne_zero (hd.1 i).1.ne_zero) (Nat.pos_of_ne_zero (hd.1 i).2.ne_zero)) ha (compact_cons_coprime q W hWj hd.2.2)

#print axioms compact_affine_roots_disjoint
#print axioms compact_compatible_pair_residue
end Erdos287.CompactPole
