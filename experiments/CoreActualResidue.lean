import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.ModEq
import ArithmeticCorePeel
open scoped BigOperators
namespace CoreActualResidue
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open ArithmeticCorePeel

/-- The bit difference across the same fixed outside list is the switch mass. -/
theorem switch_identity (n : ℚ) (h : 0<n) :
    1/n-1/(n+1)=1/(n*(n+1)) := by
  have h0 : n≠0 := ne_of_gt h
  have h1 : n+1≠0 := by positivity
  field_simp
  ring

/-- A common integer clearing multiplier converts equal exact reciprocal
switch masses into equal row residues. No assumption about the target's
integer value is needed, since this is comparing two completions. -/
theorem row_equal_of_exact_mass {ι : Type*} (S : Finset ι)
    (d w : ι→ℕ) (q D : ℕ) (x y : ι→Bool)
    (hdi : ∀ i∈S, (d i:ℚ)≠0)
    (hD : ∀ i∈S, (D:ℚ)/(d i:ℚ)=(w i:ℚ))
    (he : (∑ i∈S,if x i then (1:ℚ)/(d i:ℚ) else 0)=
      ∑ i∈S,if y i then (1:ℚ)/(d i:ℚ) else 0) :
    (∑ i∈S, if x i then w i else 0)%q =
    (∑ i∈S, if y i then w i else 0)%q := by
  have hx : (D:ℚ)*(∑ i∈S,if x i then (1:ℚ)/(d i:ℚ) else 0)=
      (∑ i∈S,if x i then (w i:ℚ) else 0) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    split_ifs
    · rw [mul_one_div,hD i hi]
    · simp
  have hy : (D:ℚ)*(∑ i∈S,if y i then (1:ℚ)/(d i:ℚ) else 0)=
      (∑ i∈S,if y i then (w i:ℚ) else 0) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    split_ifs
    · rw [mul_one_div,hD i hi]
    · simp
  rw [he,hy] at hx
  have h : (∑ i∈S,if x i then w i else 0)=(∑ i∈S,if y i then w i else 0) := by
    exact_mod_cast hx.symm
  rw [h]

def coreStarts : List ℕ :=
    [264,284,308,320,328,332,356,364,376,412,424,428,436,444,468,472,476,484,496,516,544,552,580,584,636,648,656,664,688,704,712,720,736,748,776,780,800,804,824,868,872,884,900,912,944,948,980]
def pairDen (i : Fin 47) : ℕ := coreStarts[i.val]!*(coreStarts[i.val]!+1)
def mass (x : Fin 47→Bool) : ℚ := ∑ i,if x i then (1:ℚ)/(pairDen i:ℚ) else 0

def rp : Fin 13→ℕ := ![47,53,59,67,71,73,79,83,89,97,103,107,109]
def commonD : ℕ := 15103238003812898225992822997098626231178555200
def cleared (i : Fin 47) : ℕ := commonD/pairDen i
def normFactor : Fin 13→ℕ := ![44,18,24,25,60,39,1,6,83,89,60,34,19]
def rowWeight (j : Fin 13) (i : Fin 47) : ℕ :=
    (cleared i*normFactor j) % rp j
theorem clear_exact : ∀ i : Fin 47, (commonD:ℚ)/(pairDen i:ℚ)=(cleared i:ℚ) := by decide +kernel

theorem actual_row_sums (x y : Fin 47→Bool) (he : mass x=mass y) (j : Fin 13) :
    (∑ i,if x i then rowWeight j i else 0)%rp j =
    (∑ i,if y i then rowWeight j i else 0)%rp j := by
  have h1 : (∑ i : Fin 47, if x i then cleared i else 0)=
      (∑ i : Fin 47, if y i then cleared i else 0) := by
    have hmul (z : Fin 47→Bool) :
      (commonD:ℚ)*mass z = (∑ i : Fin 47,if z i then (cleared i:ℚ) else 0) := by
      unfold mass
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      split_ifs
      · rw [mul_one_div,clear_exact i]
      · simp
    have hh := hmul x
    rw [he,hmul y] at hh
    exact_mod_cast hh.symm
  have h2 := congrArg (fun n : ℕ=>(n*normFactor j)%rp j) h1
  simp only [Finset.sum_mul] at h2
  have ht (z : Fin 47→Bool) :
      (∑ i, (if z i then cleared i else 0)*normFactor j)%rp j =
      (∑ i,if z i then rowWeight j i else 0)%rp j := by
    apply Nat.ModEq.sum
    intro i hi
    unfold Nat.ModEq
    split_ifs
    · simp [rowWeight]
    · simp
  rw [ht x,ht y] at h2
  exact h2

def expected (j : Fin 13) : List ℕ :=
    (![ [20,6,17,25],[21,20,47,31,4,28],[42,37,16,55,48],[19,6,28],
        [18,10,58],[29,64,8,28],[45,43,33],[21,71,52,15],[67,71,78,79],
        [58,85,43],[34,26,44,13],[71,27,61],[82,87,41,12] ] : Fin 13→List ℕ) j

theorem actual_weights_match : ∀ j : Fin 13,
    ((List.ofFn (fun i : Fin 47=>rowWeight j i)).filter (·≠0)) = expected j := by decide +kernel

theorem residual_pair_injective : ∀ a b : Fin 64,
    residue 53 finalWeights a.val=residue 53 finalWeights b.val →
    residue 10 [13969410,5423418,4304300,2412300,2061675,1205204] a.val=
      residue 10 [13969410,5423418,4304300,2412300,2061675,1205204] b.val → a=b := by decide +kernel

def bitMask (x : Fin 47→Bool) (indices : List (Fin 47)) : ℕ :=
  (indices.zipIdx.map fun (i,k)=>if x i then 2^k else 0).sum

/-- Every core row residue is the exact same weighted sum over its
nonzero positions.  This identity is for arbitrary assignments. -/
theorem zero_positions_removed (x : Fin 47→Bool) (j : Fin 13) :
    (∑ i,if x i then rowWeight j i else 0) =
    ∑ i ∈ Finset.univ.filter (fun i=>rowWeight j i≠0),
       if x i then rowWeight j i else 0 := by
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro i hi hni
  have hzero : rowWeight j i=0 := by
    by_contra h
    exact hni (Finset.mem_filter.mpr ⟨hi,h⟩)
  simp [hzero]

/-- Exact integer mass after clearing determines the last digit
used by the compact residual decoder. -/
theorem residual_weight_match (i : Fin 6) :
    (977299923600:ℚ)/((![264,424,476,636,688,900] : Fin 6→ℕ) i *
      ((![264,424,476,636,688,900] : Fin 6→ℕ) i+1):ℕ) =
      ((![13969410,5423418,4304300,2412300,2061675,1205204] : Fin 6→ℕ) i:ℚ) := by
  fin_cases i <;> decide +kernel

#print axioms zero_positions_removed
#print axioms residual_weight_match
#print axioms actual_row_sums
#print axioms actual_weights_match
#print axioms residual_pair_injective
end CoreActualResidue
