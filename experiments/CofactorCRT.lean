module
public import CofactorPairReduction
public import Mathlib.Data.Nat.ModEq
@[expose] public section
namespace Erdos287

/-- For fixed cofactors a,b the candidate sites are a single residue
    class modulo their product. This is an exact progression statement. -/
theorem adjacent_cofactor_same_residue (a b d e : Nat)
    (ha : a∣d) (hb : b∣d+1) (ha' : a∣e) (hb' : b∣e+1)
    (hc : a.Coprime b) :
    Nat.ModEq (a*b) d e := by
  have hmoda : Nat.ModEq a d e := ha.modEq_zero_nat.trans ha'.modEq_zero_nat.symm
  have hmodb : Nat.ModEq b d e := by
    have h : Nat.ModEq b (d+1) (e+1) := hb.modEq_zero_nat.trans hb'.modEq_zero_nat.symm
    exact Nat.ModEq.add_right_cancel' _ h
  have h := Nat.modEq_and_modEq_iff_modEq_lcm.mp ⟨hmoda,hmodb⟩
  rwa [hc.lcm_eq_mul] at h

theorem cofactor_progression_preserved (a b d t : Nat)
    (ha : a∣d) (hb : b∣d+1) :
    a∣d+(a*b)*t ∧ b∣(d+(a*b)*t)+1 := by
  constructor
  · apply Nat.dvd_add ha
    rw [Nat.mul_assoc]
    exact Nat.dvd_mul_right _ _
  · rw [show d+a*b*t+1=(d+1)+a*b*t by omega]
    apply Nat.dvd_add hb
    rw [show a*b*t=b*(a*t) by ac_rfl]
    exact Nat.dvd_mul_right _ _

theorem cofactor_linear_parameter (a b d e : Nat)
    (ha : a∣d) (hb : b∣d+1) (ha' : a∣e) (hb' : b∣e+1)
    (hc : a.Coprime b) (hle : d≤e) :
    ∃ k : Nat, e=d+a*b*k := by
  have h := adjacent_cofactor_same_residue a b d e ha hb ha' hb' hc
  have hd := (Nat.modEq_iff_dvd' hle).1 h
  obtain ⟨k,hk⟩ := hd
  exact ⟨k,by omega⟩

theorem cofactor_quotient_parameter (a b p q p' q' : Nat)
    (ha : 0<a) (hb : 0<b)
    (h : a*p+1=b*q) (h' : a*p'+1=b*q') (hle : p≤p') :
    ∃ k : Nat, p'=p+b*k ∧ q'=q+a*k := by
  have hc := adjacent_cofactor_coprime a b p q h
  have h1 : a∣a*p := Nat.dvd_mul_right _ _
  have h2 : b∣a*p+1 := by rw [h];exact Nat.dvd_mul_right _ _
  have h3 : a∣a*p' := Nat.dvd_mul_right _ _
  have h4 : b∣a*p'+1 := by rw [h'];exact Nat.dvd_mul_right _ _
  obtain ⟨k,hk⟩ := cofactor_linear_parameter a b (a*p) (a*p') h1 h2 h3 h4 hc (Nat.mul_le_mul_left _ hle)
  have hpk : p'=p+b*k := by
    apply Nat.eq_of_mul_eq_mul_left ha
    simpa [Nat.mul_add,Nat.mul_assoc] using hk
  refine ⟨k,hpk,?_⟩
  apply Nat.eq_of_mul_eq_mul_left hb
  rw [←h',Nat.mul_add,←h,hpk,Nat.mul_add]
  ac_rfl

#print axioms cofactor_linear_parameter
#print axioms cofactor_quotient_parameter
#print axioms adjacent_cofactor_same_residue
#print axioms cofactor_progression_preserved
end Erdos287
