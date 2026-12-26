import AnchorMaxDisplacement
import AnchorDisplacement
open scoped BigOperators
namespace Erdos287
/-- At a run witness index, each earlier witnessed run accounts for
one unit gap, and each later witnessed run accounts for one double
gap. The two constraints imply a triangular displacement penalty. -/
theorem run_index_min_defect (a b : ℕ) (ys : List ℕ)
    (hg : smallGaps (a::ys)) (hm : (a::ys).getLast (by simp)=b)
    (i : Fin (a::ys).length) (L R : ℕ)
    (hL : (a::ys)[i.val]+L≤a+2*i.val)
    (hR : (a::ys)[i.val]+(ys.length-i.val)+R≤b) :
    min L R≤sizeExtreme false a b (a::ys).length i.val-(a::ys)[i.val] := by
  simp only [sizeExtreme,Bool.false_eq_true,↓reduceIte,List.length_cons]
  omega
#print axioms run_index_min_defect

theorem run_index_max_defect (a b : ℕ) (ys : List ℕ)
    (hg : smallGaps (a::ys)) (hm : (a::ys).getLast (by simp)=b)
    (i : Fin (a::ys).length) (L R : ℕ)
    (hL : a+i.val+L≤(a::ys)[i.val])
    (hR : b+R≤(a::ys)[i.val]+2*(ys.length-i.val)) :
    min L R≤(a::ys)[i.val]-sizeExtreme true a b (a::ys).length i.val := by
  simp only [sizeExtreme,ite_true,List.length_cons]
  omega
#print axioms run_index_max_defect

/-- Exact mass transfer for any injective list-index witness family.
The span constraints are explicit rather than inferred from a count
alone. -/
theorem run_witness_mass (a b : ℕ) (ys : List ℕ) (r : ℕ)
    (ha : 0 < a) (hp : ∀ d∈a::ys,0 < d) (hg : smallGaps (a::ys))
    (hm : (a::ys).getLast (by simp)=b) (hb : 3≤b)
    (f : Fin r → Fin (a::ys).length) (hf : Function.Injective f)
    (hL1 : ∀ j, (a::ys)[(f j).val]+j.val≤a+2*(f j).val)
    (hR1 : ∀ j, (a::ys)[(f j).val]+(ys.length-(f j).val)+(r-1-j.val)≤b)
    (hL2 : ∀ j, a+(f j).val+j.val≤(a::ys)[(f j).val])
    (hR2 : ∀ j, b+(r-1-j.val)≤(a::ys)[(f j).val]+2*(ys.length-(f j).val)) :
    sizeMinMass a b (a::ys).length+
      ((∑ j : Fin r,min j.val (r-1-j.val):ℕ):ℚ)/(((b-1:ℕ):ℚ)*((b-2:ℕ):ℚ))≤unitSum (a::ys)
      ∧ unitSum (a::ys)+
      ((∑ j : Fin r,min j.val (r-1-j.val):ℕ):ℚ)/(((b-1:ℕ):ℚ)*((b-2:ℕ):ℚ))≤sizeMaxMass a b (a::ys).length := by
  classical
  let D : ℚ := ((b-1:ℕ):ℚ)*((b-2:ℕ):ℚ)
  have hD : 0 < D := by
    dsimp [D]
    exact mul_pos (by exact_mod_cast (by omega : 0 < b-1)) (by exact_mod_cast (by omega : 0 < b-2))
  let lo : Fin (a::ys).length→ℕ := fun i=>sizeExtreme false a b (a::ys).length i.val-(a::ys)[i.val]
  let hi : Fin (a::ys).length→ℕ := fun i=>(a::ys)[i.val]-sizeExtreme true a b (a::ys).length i.val
  let w : Fin r→ℕ := fun j=>min j.val (r-1-j.val)
  have h1 : ∑ j,w j≤∑ i,lo i := by
    calc
      _ ≤ ∑ j,lo (f j) := Finset.sum_le_sum (fun j _=>run_index_min_defect a b ys hg hm (f j) j.val (r-1-j.val) (hL1 j) (hR1 j))
      _ = ∑ i∈Finset.univ.image f,lo i := by rw [Finset.sum_image (fun _ _ _ _ e=>hf e)]
      _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have h2 : ∑ j,w j≤∑ i,hi i := by
    calc
      _ ≤ ∑ j,hi (f j) := Finset.sum_le_sum (fun j _=>run_index_max_defect a b ys hg hm (f j) j.val (r-1-j.val) (hL2 j) (hR2 j))
      _ = ∑ i∈Finset.univ.image f,hi i := by rw [Finset.sum_image (fun _ _ _ _ e=>hf e)]
      _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have hl := anchor_min_displacement_budget a b ys ha hp hg hm
  have hh := anchor_max_displacement_budget a b ys ha hp hg hm
  have h1q : ((∑ j,w j:ℕ):ℚ)/D≤((∑ i,lo i:ℕ):ℚ)/D :=
    (div_le_div_iff_of_pos_right hD).mpr (by exact_mod_cast h1)
  have h2q : ((∑ j,w j:ℕ):ℚ)/D≤((∑ i,hi i:ℕ):ℚ)/D :=
    (div_le_div_iff_of_pos_right hD).mpr (by exact_mod_cast h2)
  rw [←Nat.cast_sum] at hl hh
  change sizeMinMass a b (a::ys).length+((∑ i,lo i:ℕ):ℚ)/D≤unitSum (a::ys) at hl
  change unitSum (a::ys)+((∑ i,hi i:ℕ):ℚ)/D≤sizeMaxMass a b (a::ys).length at hh
  change sizeMinMass a b (a::ys).length+((∑ j,w j:ℕ):ℚ)/D≤unitSum (a::ys) ∧
    unitSum (a::ys)+((∑ j,w j:ℕ):ℚ)/D≤sizeMaxMass a b (a::ys).length
  constructor <;> linarith
#print axioms run_witness_mass
end Erdos287
