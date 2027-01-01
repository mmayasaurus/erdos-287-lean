import CrootParityMassBarrier
namespace Erdos287
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def pairRight (a i:ℕ):ℕ:=a+2*i+2
def pairPick (S:Finset ℕ) (a i:ℕ):ℕ :=
  if pairRight a i∈S then pairRight a i else pairRight a i-1

theorem pair_pick_injective (S:Finset ℕ) (a:ℕ) : Function.Injective (pairPick S a) := by
  intro i j h
  unfold pairPick pairRight at h
  split at h <;> split at h <;> omega

theorem pair_pick_mem (S:Finset ℕ) (a N:ℕ) (hg:gapSafe S a (a+2*N)) (i:ℕ) (hi:i<N) :
    pairPick S a i∈S := by
  unfold pairPick
  split
  · assumption
  · rename_i h
    have hh:=hg.2.2 (pairRight a i-1) (by unfold pairRight;omega) (by unfold pairRight;omega)
    exact hh.resolve_right (by simpa [pairRight,show a+2*i+2-1+1=a+2*i+2 by omega] using h)

def pairGreedy (a N:ℕ):Finset ℕ := insert a ((Finset.range N).image (pairRight a))
def pairSample (S:Finset ℕ) (a N:ℕ):Finset ℕ := insert a ((Finset.range N).image (pairPick S a))

theorem pair_sample_sub (S:Finset ℕ) (a N:ℕ) (hg:gapSafe S a (a+2*N)) :
    pairSample S a N⊆S := by
  intro n hn
  rcases Finset.mem_insert.mp hn with rfl|hn
  · exact hg.1
  · obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hn
    exact pair_pick_mem S a N hg i (Finset.mem_range.mp hi)

theorem pair_sample_mass (S:Finset ℕ) (a N:ℕ) (ha:0<a) :
    crootMass (pairGreedy a N)≤crootMass (pairSample S a N) := by
  have h1:a∉(Finset.range N).image (pairRight a) := by
    intro h
    obtain ⟨i,hi,he⟩:=Finset.mem_image.mp h
    unfold pairRight at he;omega
  have h2:a∉(Finset.range N).image (pairPick S a) := by
    intro h
    obtain ⟨i,hi,he⟩:=Finset.mem_image.mp h
    unfold pairPick pairRight at he
    split at he <;> omega
  unfold crootMass pairGreedy pairSample
  rw [Finset.sum_insert h1,Finset.sum_insert h2,Finset.sum_image,Finset.sum_image]
  · apply add_le_add_right
    apply Finset.sum_le_sum
    intro i hi
    have hp:0<pairPick S a i:=by unfold pairPick pairRight;split<;>omega
    have hq:0<pairRight a i:=by unfold pairRight;omega
    have hp':(0:ℚ)<pairPick S a i:=by exact_mod_cast hp
    have hq':(0:ℚ)<pairRight a i:=by exact_mod_cast hq
    apply (div_le_div_iff₀ hq' hp').2
    have hle:pairPick S a i≤pairRight a i:=by unfold pairPick;split<;>omega
    exact_mod_cast (show 1*pairPick S a i≤1*pairRight a i by omega)
  · exact fun i hi j hj h=>pair_pick_injective S a h
  · intro i hi j hj h
    unfold pairRight at h;omega

-- If no extra point was chosen in any pair, the right endpoint and
-- the gap rule force all pairs to choose their right members.
theorem pair_sample_exact (S:Finset ℕ) (a N:ℕ)
    (hg:gapSafe S a (a+2*N)) (he:S=pairSample S a N) :
    S=pairGreedy a N := by
  have hr:∀ i<N,pairRight a i∈S:=by
    intro i hi
    apply Nat.decreasingInduction
      (n:=N-1) (motive:=fun i _ => pairRight a i∈S) _ _ (by omega)
    · intro i hlt hs
      have hno:pairRight a i+1∉S:=by
        intro h
        rw [he] at h
        rcases Finset.mem_insert.mp h with h|h
        · unfold pairRight at h;omega
        · obtain ⟨j,hj,hj'⟩:=Finset.mem_image.mp h
          have hji:j=i+1:=by unfold pairPick pairRight at hj';split at hj'<;>omega
          subst j
          unfold pairPick at hj'
          rw [if_pos hs] at hj'
          unfold pairRight at hj';omega
      exact (hg.2.2 (pairRight a i) (by unfold pairRight;omega) (by unfold pairRight;omega)).resolve_right hno
    · have hN:0<N:=by omega
      have hEq:pairRight a (N-1)=a+2*N:=by unfold pairRight;omega
      rw [hEq]
      exact hg.2.1
  calc
    S=pairSample S a N:=he
    _=pairGreedy a N:=by
      unfold pairSample pairGreedy
      congr 1
      apply Finset.image_congr
      intro i hi
      exact if_pos (hr i (Finset.mem_range.mp hi))

theorem pair_mass_gap (S:Finset ℕ) (a N:ℕ) (ha:0<a)
    (hS:S⊆Finset.Icc a (a+2*N)) (hg:gapSafe S a (a+2*N)) :
    S=pairGreedy a N ∨ crootMass (pairGreedy a N)+1/(a+2*N:ℕ)≤crootMass S := by
  let T:=pairSample S a N
  have ht:T⊆S:=pair_sample_sub S a N hg
  by_cases he:S=T
  · exact Or.inl (pair_sample_exact S a N hg he)
  · have hnsub:¬S⊆T:=fun h=>he (Finset.Subset.antisymm h ht)
    obtain ⟨n,hn,hno⟩:=Finset.not_subset.mp hnsub
    have hin:insert n T⊆S:=Finset.insert_subset hn ht
    have hb:=Finset.mem_Icc.mp (hS hn)
    have hn0:(0:ℚ)<n:=by exact_mod_cast (show 0<n by omega)
    have hb0:(0:ℚ)<(a+2*N:ℕ):=by exact_mod_cast (show 0<a+2*N by omega)
    have hr:(1:ℚ)/(a+2*N:ℕ)≤1/n:=(div_le_div_iff₀ hb0 hn0).2 (by exact_mod_cast (show 1*n≤1*(a+2*N) by omega))
    have hmass:=croot_mass_mono _ _ hin
    unfold crootMass at hmass
    rw [Finset.sum_insert hno] at hmass
    change 1/(n:ℚ)+crootMass T≤crootMass S at hmass
    have hbase:=pair_sample_mass S a N ha
    exact Or.inr (by linarith)
#print axioms pair_mass_gap
end
end Erdos287
namespace Erdos287
theorem pair_greedy_100_730 : crootMass (pairGreedy 100 315)<1 ∧
    1<crootMass (pairGreedy 100 315)+1/730 := by decide +kernel
theorem gap_mass_100_730 (S:Finset ℕ) (hS:S⊆Finset.Icc 100 730)
    (hg:gapSafe S 100 730) : crootMass S≠1 := by
  have h:=pair_mass_gap S 100 315 (by decide) hS hg
  rcases h with h|h
  · rw [h];exact ne_of_lt pair_greedy_100_730.1
  · intro hm
    rw [hm] at h
    exact (not_le_of_gt pair_greedy_100_730.2) h
#print axioms gap_mass_100_730
end Erdos287
