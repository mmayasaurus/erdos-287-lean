module
public import CutStateCount
public import ResidueDP
public import RequestBitset
@[expose] public section
namespace Erdos287

/-- At a fixed common denominator D, the state at positive
prime level e is represented by one numerator residue modulo
p^(v_p(D)+1-e). This is exact, including the case e>v_p(D). -/
theorem low_level_cleared_modulus (D a p e : Nat)
    (hD : 0<D) (hp : p.Prime) (he : 0<e) :
    (¬p^e∣D/(D.gcd a)) ↔ p^(D.factorization p+1-e)∣a := by
  by_cases ha : a=0
  · subst a
    simp [Nat.div_self hD, Nat.not_dvd_of_pos_of_lt (by decide : 0<1) (one_lt_pow₀ hp.one_lt (by omega : e≠0))]
  have hg : 0<D.gcd a := Nat.gcd_pos_of_pos_left _ hD
  have hq : 0<D/(D.gcd a) := Nat.div_pos (Nat.le_of_dvd hD (Nat.gcd_dvd_left D a)) hg
  rw [hp.pow_dvd_iff_le_factorization hq.ne',hp.pow_dvd_iff_le_factorization ha,
    Nat.factorization_div (Nat.gcd_dvd_left D a),Finsupp.tsub_apply,
    Nat.factorization_gcd hD.ne' ha,Finsupp.inf_apply]
  change (¬e≤D.factorization p-min (D.factorization p) (a.factorization p)) ↔
    D.factorization p+1-e≤a.factorization p
  omega

theorem cleared_state_modulus (r s : Rat) (a : Int) (D p e : Nat)
    (hD : 0<D) (hp : p.Prime) (he : 0<e) (h : r-s=Rat.divInt a (D:Int)) :
    (¬p^e∣(r-s).den) ↔ p^(D.factorization p+1-e)∣a.natAbs := by
  rw [cleared_local_state r s a D p e hD h]
  exact low_level_cleared_modulus D a.natAbs p e hD hp he

/-- For nonnegative cleared numerators, state equality is ordinary
equality of residues modulo the compressed modulus. -/
theorem cleared_state_same_residue (r s : Rat) (a b D p e : Nat)
    (hD : 0<D) (hp : p.Prime) (he : 0<e)
    (h : r-s=Rat.divInt ((a:Int)-(b:Int)) (D:Int)) :
    (¬p^e∣(r-s).den) ↔ a%p^(D.factorization p+1-e)=b%p^(D.factorization p+1-e) := by
  rw [cleared_state_modulus r s ((a:Int)-(b:Int)) D p e hD hp he h]
  let m := p^(D.factorization p+1-e)
  change m∣((a:Int)-(b:Int)).natAbs ↔ a%m=b%m
  rw [←Int.natAbs_natCast m, Int.natAbs_dvd_natAbs]
  -- use the equivalence between divisibility of differences and congruence
  rw [←Nat.modEq_iff_dvd]
  exact eq_comm

#print axioms low_level_cleared_modulus
#print axioms cleared_state_modulus
#print axioms cleared_state_same_residue
end Erdos287

namespace Erdos287
/-- The exact clear-denominator state is computed by summing
one integer weight per selected site, then taking a residue. -/
theorem subset_local_state_zero (A : List Nat) (D p e : Nat)
    (hD : 0<D) (hp : p.Prime) (he : 0<e)
    (hpos : ∀ d∈A,0<d) (hdiv : ∀ d∈A,d∣D) :
    (¬p^e∣(unitSum A).den) ↔
      ((A.map (fun d=>D/d)).sum)%p^(D.factorization p+1-e)=0 := by
  rw [unitSum_of_common_multiple A D hD hpos hdiv,Rat.den_divInt]
  simp only [Nat.cast_eq_zero,hD.ne',ite_false,Int.natAbs_natCast,Int.gcd]
  rw [low_level_cleared_modulus D _ p e hD hp he,Nat.dvd_iff_mod_eq_zero]

/-- Existing exact subset-residue DP can now check an arbitrary
anchored prime-power row, including levels below maximum depth. -/
theorem anchored_row_residue_obstruction (A B Dsites : List Nat) (D p e : Nat)
    (hp : p.Prime) (he : 0<e) (hD : 0<D)
    (hA : ∀ d∈A,0<d ∧ d∣D) (hB : ∀ d∈B,0<d ∧ d∣D)
    (hordB : B.Pairwise (· < ·)) (hordD : Dsites.Pairwise (· < ·))
    (hsub : ∀ d∈B,p^e∣d→d∈Dsites)
    (hcheck : ∀ u∈reachableResidues (p^(D.factorization p+1-e)) (Dsites.map (fun d=>D/d)),
      (((A.map (fun d=>D/d)).sum)+u)%p^(D.factorization p+1-e)≠0)
    (hs : unitSum (A++B)=1) : False := by
  let C := B.filter (fun d=>decide (p^e∣d))
  have hC : ∀ d∈C,0<d ∧ d∣D := fun d hd=>hB d (List.mem_filter.mp hd).1
  have hsl : C.Sublist Dsites := sorted_subset_sublist (hordB.filter _) hordD
    (fun d hd=>hsub d (List.mem_filter.mp hd).1 (of_decide_eq_true (List.mem_filter.mp hd).2))
  have h := future_row_completion A B p e hp he (fun d hd=>(hB d hd).1) hs
  change ¬p^e∣(unitSum (A++C)).den at h
  have hlocal := (subset_local_state_zero (A++C) D p e hD hp he
    (fun d hd=>by rcases List.mem_append.mp hd with ha|hc; exact (hA d ha).1; exact (hC d hc).1)
    (fun d hd=>by rcases List.mem_append.mp hd with ha|hc; exact (hA d ha).2; exact (hC d hc).2)).mp h
  simp only [List.map_append,List.sum_append] at hlocal
  have hr := reachable_of_sublist (p^(D.factorization p+1-e)) (hsl.map (fun d=>D/d))
  exact hcheck _ hr (by rwa [Nat.add_mod_mod])

#print axioms subset_local_state_zero
#print axioms anchored_row_residue_obstruction
end Erdos287

namespace Erdos287
theorem anchored_residue_fixture15 (B : List Nat)
    (hB : B.Pairwise (· < ·)) (hr : ∀ d∈B,6≤d ∧ d≤15)
    (hs : unitSum ([3,4,5]++B)=1) : False := by
  apply anchored_row_residue_obstruction [3,4,5] B [10,15] 360360 5 1
    (by decide) (by decide) (by decide) (by decide)
    (fun d hd=>by
      have hb := hr d hd
      exact (show ∀ n∈Finset.Icc 6 15,0<n ∧ n∣360360 by decide +kernel) d (Finset.mem_Icc.mpr hb))
    hB (by decide)
    (fun d hd hdiv=>by
      have hb := hr d hd
      have hc : ∀ n∈Finset.Icc 6 15,5^1∣n→n∈([10,15]:List Nat) := by decide +kernel
      exact hc d (Finset.mem_Icc.mpr hb) hdiv)
    _ hs
  have h : ∀ u∈(reachableResidues (5^((360360:Nat).factorization 5+1-1)) ([10,15].map (fun d=>360360/d))).toFinset,
      ((([3,4,5].map (fun d=>360360/d)).sum)+u)%5^((360360:Nat).factorization 5+1-1)≠0 := by decide +kernel
  intro u hu
  exact h u (List.mem_toFinset.mpr hu)

#print axioms anchored_residue_fixture15
end Erdos287

namespace Erdos287
theorem compressed_state_forced_sites (A B Dsites Req : List Nat) (D p e : Nat)
    (hp : p.Prime) (he : 0<e) (hD : 0<D)
    (hA : ∀ d∈A,0<d ∧ d∣D) (hB : ∀ d∈B,0<d ∧ d∣D)
    (hordB : B.Pairwise (· < ·)) (hordD : Dsites.Pairwise (· < ·))
    (hsub : ∀ d∈B,p^e∣d→d∈Dsites)
    (hreq : ∀ r ∈ Req, r ∈ Dsites → r ∈ B ∧ p^e ∣ r)
    (hcheck : (requestBits (p^(D.factorization p+1-e)) D Req Dsites).testBit
      ((p^(D.factorization p+1-e)-(A.map (fun d=>D/d)).sum%p^(D.factorization p+1-e))%p^(D.factorization p+1-e)) = false)
    (hs : unitSum (A++B)=1) : False := by
  let m := p^(D.factorization p+1-e)
  have hm : 0<m := pow_pos hp.pos _
  let C := B.filter (fun d=>decide (p^e∣d))
  have hC : ∀ d∈C,0<d ∧ d∣D := fun d hd=>hB d (List.mem_filter.mp hd).1
  have hsl : C.Sublist Dsites := sorted_subset_sublist (hordB.filter _) hordD
    (fun d hd=>hsub d (List.mem_filter.mp hd).1 (of_decide_eq_true (List.mem_filter.mp hd).2))
  have hc : ∀ r ∈ Req, r ∈ Dsites → r ∈ C := by
    intro r hr hd
    exact List.mem_filter.mpr ⟨(hreq r hr hd).1,decide_eq_true (hreq r hr hd).2⟩
  have h := future_row_completion A B p e hp he (fun d hd=>(hB d hd).1) hs
  change ¬p^e∣(unitSum (A++C)).den at h
  have hlocal := (subset_local_state_zero (A++C) D p e hD hp he
    (fun d hd=>by rcases List.mem_append.mp hd with ha|hc; exact (hA d ha).1; exact (hC d hc).1)
    (fun d hd=>by rcases List.mem_append.mp hd with ha|hc; exact (hA d ha).2; exact (hC d hc).2)).mp h
  simp only [List.map_append,List.sum_append] at hlocal
  change (((A.map (fun d=>D/d)).sum)+((C.map (fun d=>D/d)).sum))%m=0 at hlocal
  have ht : ((C.map (fun d=>D/d)).sum)%m=(m-((A.map (fun d=>D/d)).sum)%m)%m := by
    rw [Nat.add_mod] at hlocal
    have h1 := Nat.mod_lt ((A.map (fun d=>D/d)).sum) hm
    have h2 := Nat.mod_lt ((C.map (fun d=>D/d)).sum) hm
    let a := ((A.map (fun d=>D/d)).sum)%m
    let b := ((C.map (fun d=>D/d)).sum)%m
    change a<m at h1
    change b<m at h2
    change (a+b)%m=0 at hlocal
    change b=(m-a)%m
    by_cases ha : a=0
    · rw [ha,Nat.sub_zero,Nat.mod_self]
      rw [ha,Nat.zero_add,Nat.mod_eq_of_lt h2] at hlocal
      exact hlocal
    · have hlt : m-a<m := by omega
      rw [Nat.mod_eq_of_lt hlt]
      by_cases hab : a+b<m
      · rw [Nat.mod_eq_of_lt hab] at hlocal
        omega
      · rw [Nat.mod_eq_sub_mod (by omega : m≤a+b),Nat.mod_eq_of_lt (by omega : a+b-m<m)] at hlocal
        omega
  have hb := requestBits_complete m D hm Req Dsites C (hordD.imp (fun h=>ne_of_lt h)) hsl hc
  change (requestBits m D Req Dsites).testBit _=false at hcheck
  rw [ht,hcheck] at hb
  contradiction

#print axioms compressed_state_forced_sites
end Erdos287

namespace Erdos287
def largeRow449 : List Nat := (List.range' 1 120).map (fun n=>449*n)
def largeRowDen449 : Nat := 449*955888052326228459513511038256280353796626534577600
-- A fully saturated support means this local residue screen
-- alone cannot exclude an anchored target on the row.
theorem large_row449_support :
    ∀ r∈Finset.range 449,(requestBits 449 largeRowDen449 [] largeRow449).testBit r=true := by
  decide +kernel
#print axioms large_row449_support
end Erdos287

namespace Erdos287
theorem large_row449_exact_support (r : Nat) (hr : r<449) :
    ∃ vs : List Nat, vs.Sublist (largeRow449.map (fun d=>largeRowDen449/d)) ∧ vs.sum%449=r := by
  apply saturated_bitReach_all 449 (by decide) _ _ r hr
  decide +kernel
#print axioms large_row449_exact_support
end Erdos287
