import XingIntervalCofactorFreeze
open scoped BigOperators
namespace Erdos287
open Classical
noncomputable section
/-- Once physical placement removes small cofactors, substantially
taller rows can be frozen. The exact sums over 3..11 are injective. -/
theorem xing_cofactor_3_11_inj (A B:Finset ℕ)
    (hA:A⊆Finset.Icc 3 11) (hB:B⊆Finset.Icc 3 11)
    (hm:(∑ j∈A,(1:ℚ)/j)=∑ j∈B,(1:ℚ)/j):A=B:=by
  let P:Finset (Finset ℕ):=(Finset.Icc 3 11).powerset
  let f:Finset ℕ→ℕ:=fun S=>∑ j∈S,27720/j
  have hc:(P.image f).card=P.card:=by decide +kernel
  have hdiv:∀ j∈(Finset.Icc 3 11:Finset ℕ),j∣27720:=by decide +kernel
  have hcast (S:Finset ℕ) (hs:S⊆Finset.Icc 3 11): (f S:ℚ)=27720*(∑ j∈S,(1:ℚ)/j):=by
    dsimp [f]
    rw [Nat.cast_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have h0:(j:ℚ)≠0:=by exact_mod_cast (show j≠0 by have h:3≤j:=(Finset.mem_Icc.mp (hs hj)).1;omega)
    have he:((27720/j:ℕ):ℚ)*(j:ℚ)=27720:=by exact_mod_cast Nat.div_mul_cancel (hdiv j (hs hj))
    field_simp
    linarith
  have he:f A=f B:=by
    exact_mod_cast (show (f A:ℚ)=(f B:ℚ) by rw [hcast A hA,hcast B hB,hm])
  exact (Finset.card_image_iff.mp hc) (Finset.mem_powerset.mpr hA) (Finset.mem_powerset.mpr hB) he

theorem xing_cofactor_3_11_freeze (A B U:Finset ℕ) (M K p e:ℕ)
    (hp:p.Prime) (he:0<e) (hA:A⊆U) (hB:B⊆U)
    (hU:∀ n∈U,0<n∧n≤M) (hK:¬p^e∣K)
    (hM:M<12*p^e) (hlog:77<Real.log (p:ℝ))
    (hL:∀ n∈U,3*p^e≤n)
    (hgrid:((∑ n∈A,(1:ℚ)/n)-(∑ n∈B,(1:ℚ)/n)).den∣K):
    ∀ n∈U,p^e∣n→(n∈A↔n∈B) :=by
  exact xing_interval_cofactor_freeze A B U M K p e 3 11 hp he hA hB hU hK hM
    (by norm_num;exact hlog) (by decide) hL xing_cofactor_3_11_inj hgrid

/-- The neighboring shell fails at twelve: 1/3=1/4+1/12.
This is an exact collision, not a counterexample to #287. -/
theorem xing_cofactor_3_12_collision :
    ∃ A B:Finset ℕ,A⊆Finset.Icc 3 12∧B⊆Finset.Icc 3 12∧A≠B∧
      (∑ j∈A,(1:ℚ)/j)=∑ j∈B,(1:ℚ)/j := by
  refine ⟨{3},{4,12},by decide,by decide,by decide,?_⟩
  norm_num

#print axioms xing_cofactor_3_11_inj
#print axioms xing_cofactor_3_11_freeze
#print axioms xing_cofactor_3_12_collision
end
end Erdos287
