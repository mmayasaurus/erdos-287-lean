import WiderPrimePhaseGrid
import DefectMass
import MassSafeDensity
open scoped BigOperators
/-- A quantitative exceptional-start budget forces a reciprocal-mass margin
from the all-integer harmonic baseline. Only finite arithmetic is used. -/
theorem prime_phase_mass_margin_wider (a M A K H : ℕ) (ys : List ℕ)
    (hx : Erdos287.Counterexample (a::ys))
    (hm : (a::ys).getLast (by simp)=M)
    (hM : 48≤M) (hH : 0<H) (hA : M+1 < 2*A)
    (hB : A+4*H*K≤M)
    (E : Finset ℕ)
    (hE : ∀ u, (A/2≤u ∧ u≤M) → (∀ p,u≤p → p≤u+H → ¬p.Prime) → u∈E) :
    (∑ i∈Finset.Ico a M,(1:ℚ)/(i+1)) + (K:ℚ)/M
      ≤ 2 + 2*(E.card:ℚ)/((H:ℚ)*M) := by
  classical
  let xs := a::ys
  have hg := hx.2.2.1
  have hmin : ∀ d∈xs,a≤d := by
    intro d hd
    rcases List.mem_cons.mp hd with rfl|hd
    · exact le_rfl
    · exact ((List.pairwise_cons.mp (Erdos287.smallGaps_ordered _ hg)).1 _ hd).le
  have hlast : (a::ys)[ys.length]'(by simp)=M := by
    have hh := List.getElem_length_sub_one_eq_getLast (l:=a::ys) (by simp)
    simpa using hh.trans hm
  have hmax : ∀ d∈xs,d≤M := by
    intro d hd
    obtain ⟨j,hj,heq⟩ := List.mem_iff_getElem.mp hd
    have hh := Erdos287.gap_index_distance (a::ys) hg j ys.length (by simpa [xs] using hj) (by simp)
    rw [hlast,heq] at hh
    omega
  have hspan := Erdos287.counterexample_endpoint_bounds a M ys hx hm
  have hmem : M∈xs := hm ▸ List.getLast_mem (by simp [xs])
  have ha : a < A := by omega
  have hp := prime_phase_grid_wider xs M A K H hx hmax hM hH (by omega) hB
    ⟨a,by simp [xs],ha⟩ ⟨M,hmem,hB⟩ E hE
  let U := Finset.Ico a M
  have hpos : 0 < a := by have := hx.2.1 a (by simp); omega
  have hgap : ∀ i∈U,i∈xs.toFinset ∨ i+1∈xs.toFinset := by
    intro i hi
    obtain ⟨hi1,hi2⟩ := Finset.mem_Ico.mp hi
    by_cases h1:i=a
    · left; simp [xs,h1]
    by_cases h2:i+1=M
    · right; simpa [h2] using hmem
    simpa using Erdos287.gap_two_internal_hit xs i hg ⟨a,by simp [xs],by omega⟩ ⟨M,hmem,by omega⟩
  let V := U.filter (fun i=>i∈xs.toFinset ∧ i+1∈xs.toFinset)
  have hS : oneGaps xs.toFinset 0 M⊆V.image (fun i=>i+1) := by
    intro i hi
    obtain ⟨hi,hs,ht⟩ := Finset.mem_filter.mp hi
    obtain ⟨hi1,hi2⟩ := Finset.mem_Icc.mp hi
    have hlow := hmin (i-1) (by simpa using ht)
    apply Finset.mem_image.mpr
    refine ⟨i-1,Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hlow,by omega⟩,ht,?_⟩,by omega⟩
    simpa [show i-1+1=i by omega] using hs
  have hc := Finset.card_le_card hS
  rw [Finset.card_image_of_injective _ (fun i j h=>by omega)] at hc
  have hp' := hp.trans (Nat.add_le_add_right (Nat.mul_le_mul_right H hc) _)
  have hsum : (∑ d∈xs.toFinset,(1:ℚ)/d)=1 := by
    rw [List.sum_toFinset _ (Erdos287.smallGaps_nodup _ hg)]
    exact (Erdos287.unitSum_one_iff _ (fun d hd=>by have := hx.2.1 d hd;omega)).mpr hx.2.2.2
  have hm' := Erdos287.defect_mass_one xs.toFinset U M (by omega)
    (fun i hi=>by have hh := Finset.mem_Ico.mp hi;omega) hgap hsum
  change (∑ i∈U,(1:ℚ)/(i+1)) + (V.card:ℚ)/M ≤ 2 at hm'
  have hq : (K:ℚ)*H ≤ (V.card:ℚ)*H+2*(E.card:ℚ) := by exact_mod_cast hp'
  have hHq : (0:ℚ) < H := by exact_mod_cast hH
  have hMq : (0:ℚ) < M := by exact_mod_cast (show 0 < M by omega)
  have hh : (K:ℚ)/M ≤ (V.card:ℚ)/M + 2*(E.card:ℚ)/((H:ℚ)*M) := by
    field_simp
    nlinarith
  change (∑ i∈U,(1:ℚ)/(i+1)) + (K:ℚ)/M ≤ _
  linarith
#print axioms prime_phase_mass_margin_wider
