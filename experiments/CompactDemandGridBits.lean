import CompactDemandGridIntervalGrow
import FrozenPositiveBitset
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem positiveBits_sound (w:ℕ→ℕ) (xs:List ℕ) (hnd:xs.Nodup)
    (k:ℕ) (hk:(positiveBits w xs).testBit k=true):
    ∃ U⊆xs.toFinset, (∑ x∈U,w x)=k := by
  classical
  induction xs generalizing k with
  | nil =>
    change (2^1-1:ℕ).testBit k=true at hk
    rw [Nat.testBit_two_pow_sub_one] at hk
    have hz:k=0:=by simp at hk; omega
    exact ⟨∅,by simp,by simp [hz]⟩
  | cons x xs ih =>
    have hn:xs.Nodup:=(List.nodup_cons.mp hnd).2
    simp only [positiveBits,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftLeft,
      Bool.and_eq_true,decide_eq_true_eq] at hk
    rcases hk with h|⟨hle,h⟩
    · obtain ⟨U,hU,he⟩:=ih hn k h
      exact ⟨U,hU.trans (by simp),he⟩
    · obtain ⟨U,hU,he⟩:=ih hn (k-w x) h
      have hx:x∉U:=fun hx=>(List.nodup_cons.mp hnd).1 (List.mem_toFinset.mp (hU hx))
      refine ⟨insert x U,?_ ,?_⟩
      · simpa using Finset.insert_subset_insert x hU
      · rw [Finset.sum_insert hx,he]
        omega

theorem grid_bits_interval (E L M:ℕ) (xs:List ℕ) (hnd:xs.Nodup)
    (hcheck:(positiveBits (fun x=>E/x) xs >>> L) &&& (2^M-1)=2^M-1):
    ∀ j<M,L+j∈gridSubsetNumerators E xs.toFinset := by
  intro j hj
  have h:=congrArg (fun n:ℕ=>n.testBit j) hcheck
  simp only [Nat.testBit_and,Nat.testBit_shiftRight,Nat.testBit_two_pow_sub_one,
    decide_eq_true_eq] at h
  simp [hj] at h
  obtain ⟨U,hU,he⟩:=positiveBits_sound (fun x=>E/x) xs hnd (L+j) (by simpa [Nat.add_comm] using h)
  exact Finset.mem_image.mpr ⟨U,Finset.mem_powerset.mpr hU,he⟩

#print axioms positiveBits_sound
#print axioms grid_bits_interval
end Erdos287
