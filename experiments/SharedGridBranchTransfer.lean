import SharedGridBranch28
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 1000000

/-- A general exact transfer from actual selected denominators to
a cofactor row and its allowed complementary denominator pool. -/
theorem actual_selection_shared_grid (S I:Finset ℕ) (p C D:ℕ)
    (hS:S⊆I) (hp:p.Prime) (hC:0<C) (hD:0<D) (hpC:¬p∣C) (hpD:¬p∣D)
    (hI:∀ n∈I,0<n ∧ (if p∣n then n/p∣C else n∣D))
    (hs:∑ n∈S,(1:ℚ)/n=1) :
    p*(C/Nat.gcd C D)∣∑ n∈S.filter (fun n=>p∣n),C/(n/p) := by
  classical
  let R:=S.filter (fun n=>p∣n)
  let T:=S.filter (fun n=>¬p∣n)
  let J:=R.image (fun n=>n/p)
  have hJ:∀ j∈J,0<j ∧ j∣C:=by
    intro j hj
    obtain ⟨n,hn,rfl⟩:=Finset.mem_image.mp hj
    obtain ⟨hnS,hnp⟩:=Finset.mem_filter.mp hn
    have h:=hI n (hS hnS)
    have hpos:0<n/p:=Nat.div_pos (Nat.le_of_dvd h.1 hnp) hp.pos
    exact ⟨hpos,by simpa [hnp] using h.2⟩
  have hT:∀ n∈T,0<n ∧ n∣D:=by
    intro n hn
    obtain ⟨hnS,hnp⟩:=Finset.mem_filter.mp hn
    have h:=hI n (hS hnS)
    exact ⟨h.1,by simpa [hnp] using h.2⟩
  have hinj:Set.InjOn (fun n:ℕ=>n/p) ↑R:=by
    intro n hn m hm he
    have hn':p∣n:=(Finset.mem_filter.mp (show n∈R from hn)).2
    have hm':p∣m:=(Finset.mem_filter.mp (show m∈R from hm)).2
    calc
      n=(n/p)*p:=(Nat.div_mul_cancel hn').symm
      _=(m/p)*p:=by change n/p=m/p at he;rw [he]
      _=m:=Nat.div_mul_cancel hm'
  have hrow:(∑ j∈J,(1:ℚ)/(p*j:ℕ))=∑ n∈R,(1:ℚ)/n:=by
    dsimp [J]
    rw [Finset.sum_image hinj]
    apply Finset.sum_congr rfl
    intro n hn
    rw [Nat.mul_comm,Nat.div_mul_cancel (Finset.mem_filter.mp hn).2]
  have hsum:(∑ j∈J,(1:ℚ)/(p*j:ℕ))+(∑ n∈T,(1:ℚ)/n)=1:=by
    rw [hrow,show R=S.filter (fun n=>p∣n) by rfl,show T=S.filter (fun n=>¬p∣n) by rfl,
      Finset.sum_filter_add_sum_filter_not]
    exact hs
  have h:=actual_shared_grid_numerator J T p C D hp hC hD hpC hpD hJ hT hsum
  dsimp [J] at h
  rw [Finset.sum_image hinj] at h
  exact h

/-- The complete selected-denominator statement for the branch,
not just its projected prime row. -/
theorem branch28_actual_exclusion (S:Finset ℕ)
    (hS:S⊆Finset.Icc 3 28) (h28:28∈S)
    (hbranch:∀ n∈S,¬7∣n→¬4∣n)
    (hs:∑ n∈S,(1:ℚ)/n=1) : False := by
  let I:=(Finset.Icc 3 28).filter (fun n=>7∣n ∨ ¬4∣n)
  have hSI:S⊆I:=by
    intro n hn
    exact Finset.mem_filter.mpr ⟨hS hn,by by_cases h:7∣n;exact Or.inl h;exact Or.inr (hbranch n hn h)⟩
  have hI:∀ n∈I,0<n ∧ (if 7∣n then n/7∣12 else n∣1434168450):=by decide +kernel
  have h:=actual_selection_shared_grid S I 7 12 1434168450 hSI (by decide) (by decide) (by decide) (by decide) (by decide) hI hs
  have hmod:7*(12/Nat.gcd 12 1434168450)=14:=by decide
  rw [hmod] at h
  let R:=S.filter (fun n=>7∣n)
  have hR:R⊆({7,14,21,28}:Finset ℕ):=by
    intro n hn
    have h':∀ n∈(Finset.Icc 3 28).filter (fun n=>7∣n),n∈({7,14,21,28}:Finset ℕ):=by decide +kernel
    exact h' n (Finset.mem_filter.mpr ⟨hS (Finset.mem_filter.mp hn).1,(Finset.mem_filter.mp hn).2⟩)
  have hh:∀ R∈({7,14,21,28}:Finset ℕ).powerset,14∣∑ n∈R,12/(n/7)→R=∅:=by decide +kernel
  have he:R=∅:=hh R (Finset.mem_powerset.mpr hR) h
  have h28R:28∈R:=Finset.mem_filter.mpr ⟨h28,by decide⟩
  rw [he] at h28R
  simp at h28R
#print axioms actual_selection_shared_grid
#print axioms branch28_actual_exclusion
end Erdos287
