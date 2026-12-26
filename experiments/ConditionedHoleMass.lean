import ConditionedHolePath
import FiniteMassBracketing
import ForcedHoleCongruence
open scoped BigOperators
namespace ConditionedHoles

def mass {h : ℕ} (v : ℕ→ℕ) (C : ℚ) (x : Fin h→ℕ) : ℚ :=
  C-∑ i,(1:ℚ)/v (x i)

/-- The two sides of each slide differ by at most G/A². -/
theorem slide_mass_bound (v : ℕ→ℕ) (N h A G : ℕ) (C : ℚ)
    (hv : StrictMono v) (hA : 0 < A)
    (hmin : ∀ i < N,A≤v i)
    (hstep : ∀ i,i+1 < N → v (i+1)≤v i+G)
    (x y : Fin h→ℕ) (hx : feasible v N h x) (hs : slide x y) :
    |mass v C x-mass v C y|≤(G:ℚ)/((A:ℚ)*A) := by
  classical
  obtain ⟨i,hi,rfl⟩ := hs
  let z := Function.update x i (x i-1)
  have hiN := hx.1 i
  have he : x i-1+1=x i := by omega
  have hv1 := hmin (x i) hiN
  have hv2 := hmin (x i-1) (by omega)
  have hg := hstep (x i-1) (by omega)
  rw [he] at hg
  have hmon : v (x i-1)≤v (x i) := hv.monotone (by omega)
  have hsum : (∑ j∈Finset.univ.erase i,(1:ℚ)/v (z j))=
      ∑ j∈Finset.univ.erase i,(1:ℚ)/v (x j) := by
    apply Finset.sum_congr rfl
    intro j hj
    simp [z,Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have h1 := Finset.sum_erase_add (s:=Finset.univ) (fun j=>(1:ℚ)/v (z j)) (Finset.mem_univ i)
  have h2 := Finset.sum_erase_add (s:=Finset.univ) (fun j=>(1:ℚ)/v (x j)) (Finset.mem_univ i)
  have hzi : z i=x i-1 := by simp [z]
  rw [hsum,hzi] at h1
  change |mass v C x-mass v C z|≤_
  unfold mass
  have heq : C-(∑ j,(1:ℚ)/v (x j))-(C-∑ j,(1:ℚ)/v (z j))=
      (1:ℚ)/v (x i-1)-1/v (x i) := by linarith
  rw [heq,abs_of_nonneg]
  · have hp1 : 0 < (v (x i):ℚ) := by exact_mod_cast (show 0 < v (x i) by omega)
    have hp2 : 0 < (v (x i-1):ℚ) := by exact_mod_cast (show 0 < v (x i-1) by omega)
    have hAq : 0 < (A:ℚ) := by exact_mod_cast hA
    have hprod : (A:ℚ)*A≤(v (x i-1):ℚ)*v (x i) :=
      mul_le_mul (by exact_mod_cast hv2) (by exact_mod_cast hv1) hAq.le hp2.le
    have hnum : (v (x i):ℚ)-v (x i-1)≤G := by
      have hh : (v (x i):ℚ)≤(v (x i-1):ℚ)+G := by exact_mod_cast hg
      linarith
    have hnum0 : 0≤(v (x i):ℚ)-v (x i-1) := sub_nonneg.mpr (by exact_mod_cast hmon)
    rw [show (1:ℚ)/v (x i-1)-1/v (x i)=((v (x i):ℚ)-v (x i-1))/((v (x i-1):ℚ)*v (x i)) by field_simp]
    exact (div_le_div_of_nonneg_right hnum (by positivity)).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) hprod)
  · exact sub_nonneg.mpr (one_div_le_one_div_of_le (by exact_mod_cast (show 0 < v (x i-1) by omega)) (by exact_mod_cast hmon))
#print axioms slide_mass_bound

end ConditionedHoles
