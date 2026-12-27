import ReflectionRunCycle
open scoped BigOperators
namespace Erdos287

/-- When a permutation alternates two colors, the sums of its
left endpoints cancel in the signed cycle sum. Each local contact
can perturb the alternating prime-power sum only by its length. -/
theorem reflection_alternating_sum_bound {k:ℕ} (L R Q:Fin k→ℤ)
    (f:Equiv.Perm (Fin k)) (s:Fin k→ℤ) (D:Fin k→ℕ)
    (hs:∀ i,s i=1∨s i= -1) (hflip:∀ i,s (f i)= -s i)
    (hq:∀ i,L i+R i=Q i)
    (hcontact:∀ i,|R i-L (f i)|≤D i):
    |∑ i,s i*Q i|≤∑ i,(D i:ℤ):=by
  have h1:(∑ i,s i*L i)=∑ i,s (f i)*L (f i):=by
    symm
    exact Equiv.sum_comp f (fun i=>s i*L i)
  have h2:(∑ i,s (f i)*L (f i))= -∑ i,s i*L (f i):=by
    rw [←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [hflip i,neg_mul]
  have hqsum:(∑ i,s i*Q i)=∑ i,s i*(R i-L (f i)):=by
    have ha:(∑ i,s i*Q i)=∑ i,(s i*L i+s i*R i):=by
      apply Finset.sum_congr rfl
      intro i _
      rw [←hq i,mul_add]
    have hb:(∑ i,s i*(R i-L (f i)))=∑ i,(s i*R i-s i*L (f i)):=by
      apply Finset.sum_congr rfl
      intro i _
      rw [mul_sub]
    rw [ha,hb,Finset.sum_add_distrib,Finset.sum_sub_distrib,h1,h2]
    ring
  rw [hqsum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [abs_mul]
  rcases hs i with h|h <;> simp [h] <;> exact hcontact i
#print axioms reflection_alternating_sum_bound
end Erdos287
