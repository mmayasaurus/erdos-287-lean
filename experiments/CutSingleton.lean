module
public import CutFractionalCounts
public import PacketFiveResidualExact
@[expose] public section
namespace Erdos287

/-- If no individual admissible carrier can clear an active level,
then at least two future carriers are needed. This uses the actual
rational prefix, rather than the presence of a prime factor alone. -/
theorem future_two_carriers (A B : List Nat) (p e : Nat)
    (hp : p.Prime) (he : 0<e)
    (hB : ∀ d∈B,0<d)
    (hA : p^e∣(unitSum A).den)
    (hs : unitSum (A++B)=1)
    (hfail : ∀ d∈B,p^e∣d→p^e∣(unitSum (A++[d])).den) :
    2≤(B.filter (fun d=>decide (p^e∣d))).length := by
  let C := B.filter (fun d=>decide (p^e∣d))
  let D := B.filter (fun d=> !(decide (p^e∣d)))
  have hposD : ∀ d∈D,0<d := fun d hd=>hB d (List.mem_filter.mp hd).1
  have hnoD : ∀ d∈D,¬p^e∣d := by
    intro d hd
    simpa using (List.mem_filter.mp hd).2
  have hsplit := packet_filter_split B (fun d=>decide (p^e∣d))
  change unitSum B=unitSum C+unitSum D at hsplit
  have hsum : unitSum (A++C++D)=1 := by
    rw [unitSum_append] at hs
    rw [unitSum_append,unitSum_append]
    linarith
  have hnoC : ¬p^e∣(unitSum (A++C)).den := by
    intro h
    have ht := prefix_level_persists (A++C) D p e hp he hposD hnoD h
    rw [hsum] at ht
    exact (Nat.not_dvd_of_pos_of_lt (by decide) (by have :=hp.one_lt; exact one_lt_pow₀ this (by omega : e≠0))) ht
  change 2≤C.length
  cases hc : C with
  | nil =>
    rw [hc,List.append_nil] at hnoC
    exact (hnoC hA).elim
  | cons d cs =>
    cases cs with
    | nil =>
      have hm : d∈C := by rw [hc]; simp
      have hf := List.mem_filter.mp hm
      have hd : p^e∣d := of_decide_eq_true hf.2
      rw [hc] at hnoC
      exact (hnoC (hfail d hf.1 hd)).elim
    | cons d' ds => simp
#print axioms future_two_carriers
end Erdos287

namespace Erdos287
theorem future_two_carriers_fixture (B : List Nat)
    (hB : ∀ d∈B,31≤d ∧ d≤76)
    (hs : unitSum ([21,23,24,25,26,28,30]++B)=1) :
    2≤(B.filter (fun d=>decide (13∣d))).length := by
  have h := future_two_carriers [21,23,24,25,26,28,30] B 13 1 (by decide)
    (by decide) (fun d hd=>by have :=(hB d hd).1;omega)
    (by decide +kernel) hs
    (by
      intro d hd hdiv
      have h : ∀ n∈Finset.Icc 31 76,13^1∣n→13^1∣(unitSum ([21,23,24,25,26,28,30]++[n])).den := by decide +kernel
      exact h d (Finset.mem_Icc.mpr (hB d hd)) hdiv)
  simpa using h

#print axioms future_two_carriers_fixture
end Erdos287

namespace Erdos287
/-- The exact local row completion can be extracted as a forced
predicate, regardless of how many other rows overlap it. -/
theorem future_row_completion (A B : List Nat) (p e : Nat)
    (hp : p.Prime) (he : 0<e) (hB : ∀ d∈B,0<d)
    (hs : unitSum (A++B)=1) :
    ¬p^e∣(unitSum (A++B.filter (fun d=>decide (p^e∣d)))).den := by
  let C := B.filter (fun d=>decide (p^e∣d))
  let D := B.filter (fun d=> !(decide (p^e∣d)))
  have hposD : ∀ d∈D,0<d := fun d hd=>hB d (List.mem_filter.mp hd).1
  have hnoD : ∀ d∈D,¬p^e∣d := by
    intro d hd
    simpa using (List.mem_filter.mp hd).2
  have hsplit := packet_filter_split B (fun d=>decide (p^e∣d))
  change unitSum B=unitSum C+unitSum D at hsplit
  have hsum : unitSum (A++C++D)=1 := by
    rw [unitSum_append] at hs
    rw [unitSum_append,unitSum_append]
    linarith
  intro h
  have ht := prefix_level_persists (A++C) D p e hp he hposD hnoD h
  rw [hsum] at ht
  exact (Nat.not_dvd_of_pos_of_lt (by decide) (by have :=hp.one_lt; exact one_lt_pow₀ this (by omega : e≠0))) ht

theorem fixture_thirteen_row_unique (B : List Nat)
    (hnd : B.Pairwise (· < ·)) (hB : ∀ d∈B,31≤d ∧ d≤76)
    (hs : unitSum ([21,23,24,25,26,28,30]++B)=1) :
    B.filter (fun d=>decide (13∣d))=[39,52] := by
  let C := B.filter (fun d=>decide (13∣d))
  have hsub : ∀ a∈C,a∈([39,52,65]:List Nat) := by
    intro a ha
    have hm := List.mem_filter.mp ha
    have hdiv : 13∣a := of_decide_eq_true hm.2
    obtain ⟨k,hk⟩ := hdiv
    have hb := hB a hm.1
    simp;omega
  have hord : C.Pairwise (· < ·) := hnd.filter _
  have hsl : C.Sublist [39,52,65] := sorted_subset_sublist hord (by decide) hsub
  have hcompletion := future_row_completion [21,23,24,25,26,28,30] B 13 1
    (by decide) (by decide) (fun d hd=>by have :=(hB d hd).1;omega) hs
  have hcases : ∀ L : List Nat, L.Sublist [39,52,65] →
      ¬13^1∣(unitSum ([21,23,24,25,26,28,30]++L)).den→L=[39,52] := by
    intro L hL
    cases hL <;> rename_i h <;> cases h <;> rename_i h <;> cases h <;> rename_i h <;> cases h <;> decide +kernel
  exact hcases C hsl hcompletion

#print axioms future_row_completion
#print axioms fixture_thirteen_row_unique
end Erdos287
