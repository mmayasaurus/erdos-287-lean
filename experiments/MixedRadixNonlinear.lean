import MixedRadixExactCoverage
namespace Erdos287

/-- Sufficient condition to extend a complete coarse interval with
a fine digit pack that covers one less than the refinement factor.
In scaled coordinates the translated coarse windows touch. -/
theorem refine_coarse_grid (f L R C t:ℕ) (hf:0 < f) (hLR:L  ≤  R)
    (hC:f-1  ≤  C) (ht:f*L  ≤  t) (hu:t  ≤  f*R+C) :
    ∃ j i:ℕ,L ≤ j ∧ j ≤ R ∧ i ≤ C ∧ f*j+i=t := by
  have hwidth:f ≤ C+1:=by omega
  have ht':t-f*L  ≤  C+f*(R-L):=by
    have hR:f*(R-L)=f*R-f*L:=Nat.mul_sub_left_distrib _ _ _
    omega
  obtain ⟨i,k,hi,hiC,hk,he⟩:=complete_interval_add_digit 0 C f (R-L) (t-f*L)
    (by omega) hf (by simpa using hwidth) (by omega) ht'
  refine ⟨L+k,i,by omega,by omega,hiC,?_⟩
  rw [Nat.mul_add]
  omega

#print axioms refine_coarse_grid
end Erdos287
