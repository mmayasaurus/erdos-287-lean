import ActualPeeledRowPartition
import PrimitivePureRowBudget
open Filter
open scoped BigOperators
namespace Erdos287

/-- A tall ordinary row can be partitioned into neutral blocks whose
mixed part lies in the peeled core and whose pure blocks satisfy
the small-error path budget. -/
theorem eventual_actual_row_class_budget (t Q:ℕ) (ht:0<t) :
    ∀ᶠ k:ℕ in atTop,∀ M B p:ℕ,M<2^(B+1)→B<t*(k+1)→
      ∀ (hp:p.Prime),p≤M→M<p*p→2^k≤M/p→∀ A A':Finset ℕ,
      (∀ n∈A,0<n ∧ n≤M)→(∀ n∈A',0<n ∧ n≤M)→
      ∀ J K:Finset ℕ,
      J⊆ordinaryRowCofactors (A'\A) p→K⊆ordinaryRowCofactors (A\A') p→
      (∑ j∈ordinaryRowCofactors (A'\A) p\J,(j:ZMod p)⁻¹)=0→
      (∑ j∈ordinaryRowCofactors (A\A') p\K,(j:ZMod p)⁻¹)=0→
      (∑ j∈J,(j:ZMod p)⁻¹)=(∑ j∈K,(j:ZMod p)⁻¹)→
      ∃ F:Finset (Finset ℕ),
        F.biUnion id=(((A\A')∪(A'\A)).filter (fun n=>p∣n)) ∧
        (↑F:Set (Finset ℕ)).PairwiseDisjoint id ∧
        ∀ H∈F,signedDelta A A' (fun n=>((Nat.lcmUpto M/n:ℕ):ZMod p)) H=0 ∧
          (H⊆(J∪K).image (fun j=>p*j) ∨
            ((H⊆A'\A ∨ H⊆A\A') ∧ Q*H.card≤M+Q)) := by
  filter_upwards [eventual_pure_tall_block_budget t Q ht] with k hk
  intro M B p hM hB hp hpM hhigh hheight A A' hA hA' J K hJ hK hJ0 hK0 hr
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨F,hF,hFd,hc⟩ := actual_peeled_row_partition A A' M p hpM hhigh hA hA' J K hJ hK hJ0 hK0 hr
  refine ⟨F,hF,hFd,?_⟩
  intro H hH
  obtain ⟨hz,h|⟨C,hC,hsub,hprim⟩⟩ := hc H hH
  · exact ⟨hz,Or.inl h⟩
  · refine ⟨hz,Or.inr ⟨?_,?_⟩⟩
    · rcases hsub with h|h
      · left
        rw [hC]
        intro n hn
        obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hn
        exact (ordinary_row_image_mem (A'\A) p j hp.pos).mp (h hj)
      · right
        rw [hC]
        intro n hn
        obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hn
        exact (ordinary_row_image_mem (A\A') p j hp.pos).mp (h hj)
    · have hb : ∀ j∈C,0<j ∧ j≤M/p ∧ j.Coprime p := by
        intro j hj
        rcases hsub with h|h
        · exact ordinary_row_cofactor_bounds (A'\A) M p hp hhigh
            (fun n hn=>hA' n (Finset.mem_sdiff.mp hn).1) j (h hj)
        · exact ordinary_row_cofactor_bounds (A\A') M p hp hhigh
            (fun n hn=>hA n (Finset.mem_sdiff.mp hn).1) j (h hj)
      have hbudget := hk M B p hM hB hp.pos hpM hhigh hheight C hb hprim
      rw [hC,Finset.card_image_of_injective _ (fun i j h=>Nat.eq_of_mul_eq_mul_left hp.pos h)]
      exact_mod_cast hbudget
#print axioms eventual_actual_row_class_budget
end Erdos287
