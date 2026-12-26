import RunDisplacement
open scoped BigOperators
namespace Erdos287
/-- Each neighboring witness segment contains at least one gap of
each type. Accumulating these local inequalities gives a two-sided
quadratic-scale mass penalty without enumerating paths. -/
theorem run_chain_mass (a b : ℕ) (ys : List ℕ) (r : ℕ)
    (ha : 0 < a) (hp : ∀ d∈a::ys,0 < d) (hg : smallGaps (a::ys))
    (hm : (a::ys).getLast (by simp)=b) (hb : 3≤b)
    (f : Fin r → Fin (a::ys).length) (hf : StrictMono f)
    (hstep : ∀ (j : ℕ) (hj : j+1 < r),
      (a::ys)[(f ⟨j,by omega⟩).val] + ((f ⟨j+1,hj⟩).val-(f ⟨j,by omega⟩).val)+1≤(a::ys)[(f ⟨j+1,hj⟩).val]
      ∧ (a::ys)[(f ⟨j+1,hj⟩).val]+1≤(a::ys)[(f ⟨j,by omega⟩).val]+2*((f ⟨j+1,hj⟩).val-(f ⟨j,by omega⟩).val)) :
    sizeMinMass a b (a::ys).length+
      ((∑ j : Fin r,min j.val (r-1-j.val):ℕ):ℚ)/(((b-1:ℕ):ℚ)*((b-2:ℕ):ℚ))≤unitSum (a::ys)
      ∧ unitSum (a::ys)+
      ((∑ j : Fin r,min j.val (r-1-j.val):ℕ):ℚ)/(((b-1:ℕ):ℚ)*((b-2:ℕ):ℚ))≤sizeMaxMass a b (a::ys).length := by
  have hlast : (a::ys)[ys.length]'(by simp)=b := by
    have hh := List.getElem_length_sub_one_eq_getLast (l:=a::ys) (by simp)
    simpa using hh.trans hm
  have hprefix : ∀ (j:ℕ) (hj:j < r),
      (a::ys)[(f ⟨j,hj⟩).val]+j≤a+2*(f ⟨j,hj⟩).val ∧
      a+(f ⟨j,hj⟩).val+j≤(a::ys)[(f ⟨j,hj⟩).val] := by
    intro j
    induction j with
    | zero =>
      intro hj
      have hh := gap_index_distance (a::ys) hg 0 (f ⟨0,hj⟩).val (by omega) (f ⟨0,hj⟩).isLt
      simp only [List.getElem_cons_zero,Nat.sub_zero] at hh
      omega
    | succ j ih =>
      intro hj
      have hh := ih (by omega)
      have hs := hstep j hj
      have hf' : (f ⟨j,by omega⟩).val < (f ⟨j+1,hj⟩).val := hf (by simpa using Nat.lt_succ_self j)
      omega
  have hsuffix : ∀ (k:ℕ) (hk:k < r),
      (a::ys)[(f ⟨r-1-k,by omega⟩).val]+(ys.length-(f ⟨r-1-k,by omega⟩).val)+k≤b ∧
      b+k≤(a::ys)[(f ⟨r-1-k,by omega⟩).val]+2*(ys.length-(f ⟨r-1-k,by omega⟩).val) := by
    intro k
    induction k with
    | zero =>
      intro hk
      have hle : (f ⟨r-1-0,by omega⟩).val≤ys.length := by have := (f ⟨r-1-0,by omega⟩).isLt; simp at this;omega
      have hh := gap_index_distance (a::ys) hg (f ⟨r-1-0,by omega⟩).val ys.length hle (by simp)
      rw [hlast] at hh
      omega
    | succ k ih =>
      intro hk
      have hh := ih (by omega)
      let j := r-1-(k+1)
      have hj : j+1 < r := by dsimp [j];omega
      have he : j+1=r-1-k := by dsimp [j];omega
      have hs := hstep j hj
      have hf' : (f ⟨j,by omega⟩).val < (f ⟨j+1,hj⟩).val := hf (by simpa using Nat.lt_succ_self j)
      have hl : (f ⟨j+1,hj⟩).val≤ys.length := by have := (f ⟨j+1,hj⟩).isLt; simp at this;omega
      have he' : (⟨j+1,hj⟩ : Fin r)=⟨r-1-k,by omega⟩ := Fin.ext he
      simp only [he'] at hs hf' hl
      have he0 : (⟨r-1-(k+1),by omega⟩ : Fin r)=⟨j,by omega⟩ := Fin.ext (by rfl)
      simp only [he0]
      have hle : (f ⟨r-1-k,by omega⟩).val≤ys.length := by have := (f ⟨r-1-k,by omega⟩).isLt; simp at this; omega 
      omega
  apply run_witness_mass a b ys r ha hp hg hm hb f hf.injective
  · intro j; exact (hprefix j.val j.isLt).1
  · intro j
    have hh := hsuffix (r-1-j.val) (by have := j.isLt; omega)
    have he : (⟨r-1-(r-1-j.val),by have := j.isLt; omega⟩ : Fin r)=j := Fin.ext (by change r-1-(r-1-j.val)=j.val; have := j.isLt; omega)
    simpa only [he] using hh.1
  · intro j; exact (hprefix j.val j.isLt).2
  · intro j
    have hh := hsuffix (r-1-j.val) (by have := j.isLt; omega)
    have he : (⟨r-1-(r-1-j.val),by have := j.isLt; omega⟩ : Fin r)=j := Fin.ext (by change r-1-(r-1-j.val)=j.val; have := j.isLt; omega)
    simpa only [he] using hh.2
#print axioms run_chain_mass
end Erdos287
