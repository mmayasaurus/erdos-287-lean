import Mathlib.Tactic
/-- A finite monotone path from below to above a target contains
a lower approximation within one step. -/
theorem discrete_bracket (f : ℕ→ℚ) (n : ℕ) (T ε : ℚ)
    (hlo : f 0≤T) (hhi : T≤f n)
    (hstep : ∀ k < n,f (k+1)-f k≤ε) (hε : 0≤ε) :
    ∃ k≤n,0≤T-f k ∧ T-f k≤ε := by
  classical
  let A := (Finset.range (n+1)).filter fun k=>f k≤T
  have hA : A.Nonempty := ⟨0,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hlo⟩⟩
  let k:=A.max' hA
  have hk := Finset.max'_mem A hA
  obtain ⟨hkr,hklo⟩ := Finset.mem_filter.mp hk
  have hkN : k≤n := by have hh:=Finset.mem_range.mp hkr;omega
  refine ⟨k,hkN,by linarith,?_⟩
  by_cases he : k=n
  · rw [he]; linarith
  · have hnext : ¬f (k+1)≤T := by
      intro h
      have hm : k+1∈A := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),h⟩
      have hh := Finset.le_max' A _ hm
      change k+1≤k at hh
      omega
    have hs := hstep k (by omega)
    linarith
#print axioms discrete_bracket
