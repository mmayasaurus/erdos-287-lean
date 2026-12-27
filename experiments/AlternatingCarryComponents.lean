import AdaptiveSparseRemainder
open scoped BigOperators
namespace Erdos287

/-- Equalities at tight gap edges imply that an alternating run
is determined by its first site. -/
theorem tight_gap_run_integrality (x:ℕ→ℚ) (a n:ℕ)
    (h:∀ j<n,x (a+j)+x (a+j+1)=1)
    (ha:carryInteger (x a)):
    ∀ j≤n,carryInteger (x (a+j)):=by
  intro j
  induction j with
  | zero => simpa using ha
  | succ j ih =>
    intro hj
    obtain ⟨z,hz⟩:=ih (by omega)
    have hh:=h j (by omega)
    rw [Nat.add_assoc] at hh
    refine ⟨1-z,?_⟩
    rw [Int.cast_sub,Int.cast_one]
    linarith

/-- Fixing a component's integer parameter is equivalent to fixing
all its tight alternating sites; the number of sites can be huge. -/
theorem tight_gap_run_binary (x:ℕ→ℚ) (a n:ℕ)
    (h:∀ j<n,x (a+j)+x (a+j+1)=1)
    (ha:x a=0∨x a=1):
    ∀ j≤n,x (a+j)=0∨x (a+j)=1:=by
  intro j
  induction j with
  | zero => simpa using ha
  | succ j ih =>
    intro hj
    have hh:=h j (by omega)
    rw [Nat.add_assoc] at hh
    rcases ih (by omega) with he|he
    · right;linarith
    · left;linarith

/-- A cache of representative starts suffices when all earlier
fractional sites are determined by earlier starts. The proof does
not require one carry per site of a long alternating component. -/
theorem representative_carry_recovery (n:ℕ) (W:ℕ→ℕ) (x:ℕ→ℚ)
    (R:Finset ℕ) (r:ℕ→ℕ)
    (hp:∀ i<n,0<W i)
    (ho:∀ i<n,∀ j<n,i<j→W j<W i)
    (hR:R⊆Finset.range n)
    (hr:∀ i<n,i∉R→
      carryInteger (x i) ∨ (r i∈R ∧ r i < i ∧ 
        (x i=x (r i) ∨ x i=1-x (r i))))
    (hrow:∀ i∈R,carryInteger (∑ j∈Finset.range n,((W j/W i:ℕ):ℚ)*x j)):
    ∀ i<n,carryInteger (x i):=by
  classical
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    by_cases hri:i∈R
    · let J:=Finset.range i
      have hI:∀ j∈J,carryInteger (x j):=fun j hj=>ih j (Finset.mem_range.mp hj) ((Finset.mem_range.mp hj).trans hi)
      let z:ℕ→ℤ:=fun j=>if h:j∈J then Classical.choose (hI j h) else 0
      have hz:∀ j∈J,x j=z j:=by
        intro j hj
        simp only [z,dite_eq_left hj]
        exact Classical.choose_spec (hI j hj)
      let Q:ℤ:=∑ j∈J,((W j/W i:ℕ):ℤ)*z j
      have hQ:(∑ j∈J,((W j/W i:ℕ):ℚ)*x j)=(Q:ℚ):=by
        rw [show Q=∑ j∈J,((W j/W i:ℕ):ℤ)*z j by rfl,Int.cast_sum]
        apply Finset.sum_congr rfl
        intro j hj
        rw [Int.cast_mul,Int.cast_natCast,hz j hj]
      have hsub:Finset.range (i+1)⊆Finset.range n:=Finset.range_mono (by omega)
      have hs:(∑ j∈Finset.range n,((W j/W i:ℕ):ℚ)*x j)=(Q:ℚ)+x i:=by
        rw [←Finset.sum_subset hsub (fun j hj hnot=>?_),Finset.sum_range_succ,hQ,Nat.div_self (hp i hi),Nat.cast_one,one_mul]
        have hji:i<j:=by simp [Finset.mem_range] at hnot;omega
        rw [Nat.div_eq_of_lt (ho i hi j (Finset.mem_range.mp hj) hji)]
        simp
      obtain ⟨v,hv⟩:=hrow i hri
      rw [hs] at hv
      exact ⟨v-Q,by rw [Int.cast_sub];linarith only [hv]⟩
    · rcases hr i hi hri with h|⟨hj,hjlt,hx⟩
      · exact h
      · obtain ⟨z,hz⟩:=ih (r i) hjlt (by omega)
        rcases hx with hh|hh
        · exact ⟨z,hh.trans hz⟩
        · exact ⟨1-z,by rw [hh,hz,Int.cast_sub,Int.cast_one]⟩

#print axioms tight_gap_run_integrality
#print axioms tight_gap_run_binary
#print axioms representative_carry_recovery
end Erdos287
