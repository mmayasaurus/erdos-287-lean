import GapNominations
open scoped BigOperators
namespace HoleInterpolation
def pos (a h s k : ℕ) (i : Fin h) : ℕ :=
  a+2*i.val+1+s+if h-k ≤ i.val then 1 else 0
def block (a h s k : ℕ) : Finset ℕ := Finset.univ.image (pos a h s k)
def kept (a b h s k : ℕ) : Finset ℕ := (Finset.Icc a b)\block a h s k
theorem pos_sep (a h s k : ℕ) (i j : Fin h) (hij : i<j) :
    pos a h s k i+2≤pos a h s k j := by
  have hlt : i.val<j.val := hij
  unfold pos
  split <;> split <;> omega
theorem pos_injective (a h s k : ℕ) : Function.Injective (pos a h s k) := by
  intro i j he
  rcases lt_trichotomy i j with hl|heq|hg
  · have hh := pos_sep a h s k i j hl
    omega
  · exact heq
  · have hh := pos_sep a h s k j i hg
    omega
theorem block_card (a h s k : ℕ) : (block a h s k).card=h := by
  rw [block,Finset.card_image_of_injective _ (pos_injective _ _ _ _)]
  simp
theorem block_internal (a b h s k : ℕ) (hk : k≤h) (hL : a+2*h+s+1≤b) :
    ∀ z∈block a h s k,a < z ∧ z < b := by
  intro z hz
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
  have hi := i.isLt
  unfold pos
  split <;> omega
theorem block_no_adjacent (a h s k : ℕ) (z : ℕ) :
    z∈block a h s k → z+1∉block a h s k := by
  intro hz hzp
  obtain ⟨i,hi,he⟩ := Finset.mem_image.mp hz
  obtain ⟨j,hj,hf⟩ := Finset.mem_image.mp hzp
  rcases lt_trichotomy i j with hl|heq|hg
  · have hh := pos_sep a h s k i j hl; omega
  · rw [heq] at he; omega
  · have hh := pos_sep a h s k j i hg; omega
theorem kept_gap (a b h s k : ℕ) (hab : a≤b) (hk : k≤h) (hL : a+2*h+s+1≤b) :
    gapSafe (kept a b h s k) a b := by
  have hin := block_internal a b h s k hk hL
  refine ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl,hab⟩,fun h=>by have hh:=hin a h;omega⟩,
    Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨hab,le_rfl⟩,fun h=>by have hh:=hin b h;omega⟩,?_⟩
  intro i hai hib
  by_cases hi : i∈block a h s k
  · exact Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,block_no_adjacent _ _ _ _ _ hi⟩)
  · exact Or.inl (Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨hai,by omega⟩,hi⟩)
theorem kept_card (a b h s k : ℕ) (hk : k≤h) (hL : a+2*h+s+1≤b) :
    (kept a b h s k).card=(b-a+1)-h := by
  have hsub : block a h s k⊆Finset.Icc a b := by
    intro z hz
    have hh := block_internal a b h s k hk hL z hz
    exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  rw [kept,Finset.card_sdiff_of_subset hsub,block_card,Nat.card_Icc]
  omega
theorem slide_stage (a h s : ℕ) : block a h s h=block a h (s+1) 0 := by
  apply congrArg (Finset.image · Finset.univ)
  funext i
  have hi:=i.isLt
  simp [pos,not_le_of_gt hi]
  omega
#print axioms pos_sep
#print axioms kept_gap
#print axioms kept_card
#print axioms slide_stage
end HoleInterpolation

namespace HoleInterpolation
def mass (a b h s k : ℕ) : ℚ := ∑ i∈kept a b h s k,(1:ℚ)/i
def omittedMass (a h s k : ℕ) : ℚ := ∑ i : Fin h,(1:ℚ)/pos a h s k i
theorem mass_identity (a b h s k : ℕ) (hk : k≤h) (hL : a+2*h+s+1≤b) :
    mass a b h s k + omittedMass a h s k = ∑ i∈Finset.Icc a b,(1:ℚ)/i := by
  have hsub : block a h s k⊆Finset.Icc a b := by
    intro z hz
    have hh := block_internal a b h s k hk hL z hz
    exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  have hh := Finset.sum_sdiff (f:=fun i : ℕ=>(1:ℚ)/i) hsub
  rw [block,Finset.sum_image (fun i _ j _ he=>pos_injective _ _ _ _ he)] at hh
  exact hh
theorem step_pos (a h s k : ℕ) (hk : k<h) (i : Fin h) :
    pos a h s (k+1) i=pos a h s k i+if i.val=h-k-1 then 1 else 0 := by
  have hi:=i.isLt
  unfold pos
  split <;> split <;> split <;> omega
theorem mass_step (a b h s k : ℕ) (hk : k<h) (hL : a+2*h+s+1≤b) :
    mass a b h s (k+1)-mass a b h s k =
      1/(pos a h s k ⟨h-k-1,by omega⟩:ℚ)-1/(pos a h s k ⟨h-k-1,by omega⟩+1:ℚ) := by
  let j : Fin h := ⟨h-k-1,by omega⟩
  have h₁ := mass_identity a b h s k (by omega) hL
  have h₂ := mass_identity a b h s (k+1) (by omega) hL
  have hD : omittedMass a h s k - omittedMass a h s (k+1) =
      1/(pos a h s k j:ℚ)-1/(pos a h s k j+1:ℚ) := by
    unfold omittedMass
    rw [←Finset.sum_sub_distrib]
    have he : (∑ i : Fin h, ((1:ℚ)/pos a h s k i-1/pos a h s (k+1) i)) =
      ∑ i : Fin h, if i=j then ((1:ℚ)/pos a h s k j-1/(pos a h s k j+1:ℚ)) else 0 := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [step_pos a h s k hk i]
      by_cases hij : i=j
      · subst i
        simp [j]
      · have hn : i.val≠h-k-1 := fun h=>hij (Fin.ext h)
        simp [hij,hn]
    rw [he]
    simp
  linarith
#print axioms mass_identity
#print axioms mass_step
end HoleInterpolation

namespace HoleInterpolation
theorem reciprocal_step_bound (a n : ℕ) (hn : a+1≤n) :
    0<(1:ℚ)/n-1/(n+1:ℚ) ∧
      (1:ℚ)/n-1/(n+1:ℚ)≤1/((a+1:ℚ)*(a+2)) := by
  have hn0 : 0<(n:ℚ) := by exact_mod_cast (show 0<n by omega)
  have hn1 : 0<(n:ℚ)+1 := by positivity
  have ha : 0<(a:ℚ)+1 := by positivity
  have ha2 : 0<(a:ℚ)+2 := by positivity
  have he : (1:ℚ)/n-1/(n+1:ℚ)=1/((n:ℚ)*(n+1)) := by field_simp; ring
  rw [he]
  refine ⟨by positivity,?_⟩
  have hq : (a:ℚ)+1≤n := by exact_mod_cast hn
  have hq2 : (a:ℚ)+2≤(n:ℚ)+1 := by linarith
  exact one_div_le_one_div_of_le (mul_pos ha ha2) (mul_le_mul hq hq2 ha2.le hn0.le)
theorem mass_step_bound (a b h s k : ℕ) (hk : k<h) (hL : a+2*h+s+1≤b) :
    0<mass a b h s (k+1)-mass a b h s k ∧
      mass a b h s (k+1)-mass a b h s k≤1/((a+1:ℚ)*(a+2)) := by
  rw [mass_step a b h s k hk hL]
  apply reciprocal_step_bound
  unfold pos
  omega
#print axioms mass_step_bound
end HoleInterpolation

namespace HoleInterpolation
theorem stage_mass (a b h s : ℕ) : mass a b h s h=mass a b h (s+1) 0 := by
  unfold mass kept
  rw [slide_stage]
theorem final_kept_gap (a b h s : ℕ) (hL : a+2*h+s≤b) :
    gapSafe (kept a b h s 0) a b := by
  have hin : ∀ z∈block a h s 0,a < z ∧ z < b := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
    have hi:=i.isLt
    unfold pos
    simp only [Nat.sub_zero]
    split <;> omega
  have hab : a≤b := by omega
  refine ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl,hab⟩,fun h=>by have hh:=hin a h;omega⟩,
    Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨hab,le_rfl⟩,fun h=>by have hh:=hin b h;omega⟩,?_⟩
  intro i hai hib
  by_cases hi : i∈block a h s 0
  · exact Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,block_no_adjacent _ _ _ _ _ hi⟩)
  · exact Or.inl (Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨hai,by omega⟩,hi⟩)
#print axioms stage_mass
#print axioms final_kept_gap
end HoleInterpolation
