module
public import FinAdapter
public import AnchorMassMinimum
@[expose] public section
namespace Erdos287
set_option maxHeartbeats 0

/-- The distance between two selected entries is between the number
of intervening steps and twice that number. -/
theorem gap_index_distance (xs : List Nat) (hg : smallGaps xs)
    (i j : Nat) (hij : i≤j) (hj : j<xs.length) :
    xs[i]'(by omega)+(j-i)≤xs[j] ∧ xs[j]≤xs[i]'(by omega)+2*(j-i) := by
  induction j generalizing i with
  | zero =>
    have : i=0 := by omega
    subst i
    simp
  | succ j ih =>
    by_cases hi : i=j+1
    · subst i
      simp
    · have hj' : j<xs.length := by omega
      have h1 := ih i (by omega) hj'
      have h2 := smallGaps_next xs hg j hj
      have h3 := List.pairwise_iff_getElem.mp (smallGaps_ordered xs hg) j (j+1) hj' hj (by omega)
      omega

def sizeMinMass (a b n : Nat) : ℚ :=
  ∑ i ∈ Finset.range n, (1:ℚ)/(min (a+2*i) (b-(n-1-i)):Nat)
def sizeMaxMass (a b n : Nat) : ℚ :=
  ∑ i ∈ Finset.range n, (1:ℚ)/(max (a+i) (b-2*(n-1-i)):Nat)

/-- Pointwise bounds from both endpoints give a two-sided mass
envelope for any fixed number of retained denominators. -/
theorem anchor_size_mass_envelope (a b : Nat) (ys : List Nat)
    (ha : 0<a) (hp : ∀ d∈a::ys, 0<d) (hg : smallGaps (a::ys))
    (hm : (a::ys).getLast (by simp)=b) :
    sizeMinMass a b (a::ys).length ≤ unitSum (a::ys) ∧
    unitSum (a::ys) ≤ sizeMaxMass a b (a::ys).length := by
  let xs := a::ys
  have hn : 0<xs.length := by simp [xs]
  have hl : xs[xs.length-1]'(by omega)=b := (List.getElem_length_sub_one_eq_getLast (by simp [xs])).trans hm
  have hbnds (i : Nat) (hi : i<xs.length) :
      max (a+i) (b-2*(xs.length-1-i))≤xs[i] ∧
      xs[i]≤min (a+2*i) (b-(xs.length-1-i)) := by
    have h1 := gap_index_distance xs hg 0 i (by omega) hi
    have h2 := gap_index_distance xs hg i (xs.length-1) (by omega) (by omega)
    have h0 : xs[0]'(by omega)=a := rfl
    rw [h0] at h1
    rw [hl] at h2
    constructor
    · apply max_le <;> omega
    · apply le_min <;> omega
  change sizeMinMass a b xs.length≤unitSum xs ∧ unitSum xs≤sizeMaxMass a b xs.length
  unfold sizeMinMass sizeMaxMass unitSum
  rw [←List.ofFn_getElem_eq_map,List.sum_ofFn,←Fin.sum_univ_eq_sum_range,←Fin.sum_univ_eq_sum_range]
  constructor
  · apply Finset.sum_le_sum
    intro i hi
    have h := (hbnds i i.isLt).2
    have hpos : 0<xs[i.val] := hp xs[i.val] (List.getElem_mem _)
    have hpos' : 0<min (a+2*(i:Nat)) (b-(xs.length-1-(i:Nat))) := by omega
    exact (div_le_div_iff₀ (by exact_mod_cast hpos') (by exact_mod_cast hpos)).mpr (by simp only [one_mul]; exact_mod_cast h)
  · apply Finset.sum_le_sum
    intro i hi
    have h := (hbnds i i.isLt).1
    have hpos : 0<xs[i.val] := hp xs[i.val] (List.getElem_mem _)
    have hpos' : 0<max (a+(i:Nat)) (b-2*(xs.length-1-(i:Nat))) := by omega
    exact (div_le_div_iff₀ (by exact_mod_cast hpos) (by exact_mod_cast hpos')).mpr (by simp only [one_mul]; exact_mod_cast h)

#print axioms anchor_size_mass_envelope
end Erdos287
