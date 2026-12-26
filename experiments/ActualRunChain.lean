import RunWitnessChain
import RunCardinality
open scoped BigOperators
namespace Erdos287
/-- Two ordered run starts in an actual list have both kinds of gaps
between them: the first selected consecutive pair witnesses a unit
gap, while the hole before the second start witnesses a double gap. -/
theorem actual_run_step (xs : List ℕ) (hg : smallGaps xs)
    (i j : Fin xs.length) (hij : i < j)
    (hi : xs[i.val]∈unitRunStarts xs.toFinset 0 (xs[j.val]+1))
    (hj : xs[j.val]-1∉xs) :
    xs[i.val]+(j.val-i.val)+1≤xs[j.val] ∧ xs[j.val]+1≤xs[i.val]+2*(j.val-i.val) := by
  have hpos : 1≤xs[i.val] := (Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1).1
  have hnext : xs[i.val]+1∈xs := by simpa using (Finset.mem_filter.mp hi).2.2.1
  obtain ⟨k,hk,hke⟩ := List.mem_iff_getElem.mp hnext
  have hpair := List.pairwise_iff_getElem.mp (smallGaps_ordered xs hg)
  have hk' : i.val < k := by
    by_contra hn
    by_cases he : k=i.val
    · subst k; omega
    · have hh := hpair k i.val hk i.isLt (by omega)
      omega
  have hkdist := gap_index_distance xs hg i.val k hk'.le hk
  have he : k=i.val+1 := by omega
  subst k
  have hj' : i.val+1 < j.val := by
    by_contra hh
    have he : j.val=i.val+1 := by have : i.val < j.val := hij; omega
    have hrel : xs[j.val]=xs[i.val]+1 := by simpa only [he] using hke
    exact hj (by rw [hrel,show xs[i.val]+1-1=xs[i.val] by omega]; exact List.getElem_mem _)
  have hprev : 0 < j.val := by omega
  have hds := gap_index_distance xs hg i.val (j.val-1) (by omega) (by omega)
  have hprevstep := smallGaps_next xs hg (j.val-1) (by omega)
  have hh : j.val-1+1=j.val := by omega
  simp only [hh] at hprevstep
  have hprevneq : xs[j.val]≠xs[j.val-1]'(by omega)+1 := by
    intro he
    exact hj (by rw [he,show xs[j.val-1]'(by omega)+1-1=xs[j.val-1]'(by omega) by omega]; exact List.getElem_mem _)
  have hprevlt := hpair (j.val-1) j.val (by omega) j.isLt (by omega)
  have htail := gap_index_distance xs hg (i.val+1) j.val (by omega) j.isLt
  omega
#print axioms actual_run_step

theorem actual_run_chain_mass (a b : ℕ) (ys : List ℕ) (r : ℕ)
    (ha : 0 < a) (hp : ∀ d∈a::ys,0 < d) (hg : smallGaps (a::ys))
    (hm : (a::ys).getLast (by simp)=b) (hb : 3≤b)
    (f : Fin r → Fin (a::ys).length) (hf : StrictMono f)
    (hr : ∀ j, (a::ys)[(f j).val]∈unitRunStarts (a::ys).toFinset 0 b) :
    sizeMinMass a b (a::ys).length+
      ((∑ j : Fin r,min j.val (r-1-j.val):ℕ):ℚ)/(((b-1:ℕ):ℚ)*((b-2:ℕ):ℚ))≤unitSum (a::ys)
      ∧ unitSum (a::ys)+
      ((∑ j : Fin r,min j.val (r-1-j.val):ℕ):ℚ)/(((b-1:ℕ):ℚ)*((b-2:ℕ):ℚ))≤sizeMaxMass a b (a::ys).length := by
  apply run_chain_mass a b ys r ha hp hg hm hb f hf
  intro j hj
  let i := f ⟨j,by omega⟩
  let k := f ⟨j+1,hj⟩
  have hik : i < k := hf (by simp [i,k])
  have hi := hr ⟨j,by omega⟩
  have hk := hr ⟨j+1,hj⟩
  have hlo := (List.pairwise_iff_getElem.mp (smallGaps_ordered _ hg)) i.val k.val i.isLt k.isLt hik
  have hi' : (a::ys)[i.val]∈unitRunStarts (a::ys).toFinset 0 ((a::ys)[k.val]+1) := by
    obtain ⟨hI,hmem⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hI).1,by omega⟩,hmem⟩
  have hno : (a::ys)[k.val]-1∉a::ys := by
    simpa using (Finset.mem_filter.mp hk).2.2.2
  exact actual_run_step (a::ys) hg i k hik hi' hno
#print axioms actual_run_chain_mass
end Erdos287
