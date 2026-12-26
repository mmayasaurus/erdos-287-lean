import PassingMaskNested
import PrimitiveZeroDecomposition
open scoped BigOperators
namespace Erdos287

/-- A nonempty inclusion-minimal zero-sum block loses its zero sum
    on every nonempty subset after removing one representative. -/
theorem primitive_remove_zero_free {G : Type*} [AddCommGroup G]
    (H : Finset ℕ) (w : ℕ→G) (a : ℕ) (ha:a∈H)
    (hprim : ∀ T⊆H,T.Nonempty→T≠H→(∑ n∈T,w n)≠0) :
    ∀ T⊆H.erase a,T.Nonempty→(∑ n∈T,w n)≠0 := by
  classical
  intro T hT hn
  apply hprim T (hT.trans (Finset.erase_subset _ _)) hn
  intro he
  subst T
  exact (Finset.notMem_erase a H) (hT ha)

/-- If an external additive-combinatorial estimate bounds every
    zero-sum-free portion by B, a primitive block has at most B+1
    members, and reciprocal mass ≤(B+1)/a. -/
theorem primitive_reciprocal_mass {G : Type*} [AddCommGroup G]
    (H : Finset ℕ) (w : ℕ→G) (a B : ℕ)
    (ha:0<a) (hH:H.Nonempty) (hlo:∀ n∈H,a≤n)
    (hprim:∀ T⊆H,T.Nonempty→T≠H→(∑ n∈T,w n)≠0)
    (hbound:∀ T⊆H,(∀ R⊆T,R.Nonempty→(∑ n∈R,w n)≠0)→T.card≤B) :
    (∑ n∈H,(1:ℚ)/n)≤((B+1:ℕ):ℚ)/a := by
  classical
  obtain ⟨x,hx⟩ := hH
  have hsize:=hbound (H.erase x) (Finset.erase_subset _ _)
    (primitive_remove_zero_free H w x hx hprim)
  have hc : H.card≤B+1 := by
    rw [Finset.card_erase_of_mem hx] at hsize
    omega
  have ha' : (0:ℚ)<a := by exact_mod_cast ha
  have hm : ∑ n∈H,(1:ℚ)/n≤∑ _n∈H,(1:ℚ)/a := by
    apply Finset.sum_le_sum
    intro n hn
    have hn' : (0:ℚ)<n := by exact_mod_cast ha.trans_le (hlo n hn)
    exact (div_le_div_iff_of_pos_left (by norm_num) hn' ha').2 (by exact_mod_cast hlo n hn)
  calc
    _ ≤ (H.card:ℚ)*(1/a) := hm.trans_eq (by simp)
    _ ≤ ((B+1:ℕ):ℚ)*(1/a) := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
    _ = _ := by ring

#print axioms primitive_remove_zero_free
#print axioms primitive_reciprocal_mass
end Erdos287
