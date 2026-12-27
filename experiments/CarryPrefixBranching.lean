import CarryFirstFractionalCut
open scoped BigOperators
namespace Erdos287

/-- An integral carry at the next unresolved site, together with
fixed earlier indicators, is equivalent to a binary choice.
This is the local branch invariant behind a terminating checker. -/
theorem prefix_next_binary (n:ℕ) (W:ℕ→ℕ) (x:ℕ→ℚ) (i:ℕ)
    (hi:i<n) (hp:0<W i)
    (ho:∀ j<n,i<j→W j<W i)
    (hI:∀ j < i,carryInteger (x j))
    (hx:0≤x i∧x i≤1)
    (hrow:carryInteger (∑ j∈Finset.range n,((W j/W i:ℕ):ℚ)*x j)):
    x i=0∨x i=1:=by
  classical
  let J:=Finset.range i
  let z:ℕ→ℤ:=fun j=>if h:j∈J then Classical.choose (hI j (Finset.mem_range.mp h)) else 0
  have hz:∀ j∈J,x j=z j:=by
    intro j hj
    simp only [z,dite_eq_left hj]
    exact Classical.choose_spec (hI j (Finset.mem_range.mp hj))
  let Q:ℤ:=∑ j∈J,((W j/W i:ℕ):ℤ)*z j
  have hQ:(∑ j∈J,((W j/W i:ℕ):ℚ)*x j)=(Q:ℚ):=by
    rw [show Q=∑ j∈J,((W j/W i:ℕ):ℤ)*z j by rfl,Int.cast_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Int.cast_mul,Int.cast_natCast,hz j hj]
  have hsub:Finset.range (i+1)⊆Finset.range n:=Finset.range_mono (by omega)
  have hs:(∑ j∈Finset.range n,((W j/W i:ℕ):ℚ)*x j)=(Q:ℚ)+x i:=by
    rw [←Finset.sum_subset hsub (fun j hj hnot=>?_),Finset.sum_range_succ,hQ,Nat.div_self hp,Nat.cast_one,one_mul]
    have hji:i<j:=by simp [Finset.mem_range] at hnot;omega
    rw [Nat.div_eq_of_lt (ho j (Finset.mem_range.mp hj) hji)]
    simp
  obtain ⟨v,hv⟩:=hrow
  rw [hs] at hv
  have he:x i=(v-Q:ℤ):=by rw [Int.cast_sub];linarith only [hv]
  rw [he] at hx
  have h0:0≤v-Q:=by exact_mod_cast hx.1
  have h1:v-Q≤1:=by exact_mod_cast hx.2
  rcases (show v-Q=0∨v-Q=1 by omega) with hh|hh <;> simp [he,hh]

/-- Any finite prefix of ordered carries certifies exactly that
prefix to be integral. This guarantee is independent of the
number of unchecked sites, but not an all-scale exclusion. -/
theorem prefix_carry_binary (n k:ℕ) (W:ℕ→ℕ) (x:ℕ→ℚ)
    (hk:k≤n)
    (hp:∀ i<n,0<W i)
    (ho:∀ i<n,∀ j<n,i<j→W j<W i)
    (hx:∀ i<n,0≤x i∧x i≤1)
    (hr:∀ i<k,carryInteger (∑ j∈Finset.range n,((W j/W i:ℕ):ℚ)*x j)):
    ∀ i<k,x i=0∨x i=1:=by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    exact prefix_next_binary n W x i (by omega) (hp i (by omega))
      (fun j hj hij=>ho i (by omega) j hj hij)
      (fun j hj=>by
        rcases ih j hj (by omega) with h|h
        · exact ⟨0,by simpa using h⟩
        · exact ⟨1,by simpa using h⟩)
      (hx i (by omega)) (hr i hi)

#print axioms prefix_next_binary
#print axioms prefix_carry_binary
end Erdos287
