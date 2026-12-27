import Rank1462OtherCounts
import Rank1168CountBounds
open scoped BigOperators
namespace Erdos287
open GreedyPrefixPack
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def rank1462UnconstrainedLo:ℕ→ℕ
  | 0=>15
  | j+1=>rank1462Next (rank1462UnconstrainedLo j)

def rank1462Back:ℕ→ℕ
  | 0=>57
  | j+1=>(rank1462Allowed.reverse.find? (fun y=>y+2≤rank1462Back j)).getD 0

theorem rank1462_backward_local :
    ∀ z:Fin 70,∀ y∈rank1462U,y+2≤z.val→
      y≤(rank1462Allowed.reverse.find? (fun s=>s+2≤z.val)).getD 0 := by decide +kernel

theorem rank1462_back_bound (h:ℕ) (x:Fin h→ℕ) (hx:pack rank1462U h x):
    ∀ j:Fin h,x j≤rank1462Back (h-1-j.val) := by
  apply rank_upper_certificate rank1462U h x hx (fun j=>rank1462Back (h-1-j))
  · intro y hy
    simp only [Nat.sub_self,rank1462Back]
    have h:∀ y∈rank1462U,y≤57:=by decide +kernel
    exact h y hy
  · intro j hj y hy hyy
    have he:h-1-j=(h-1-(j+1))+1:=by omega
    rw [he,rank1462Back]
    have hbound:∀ k,rank1462Back k≤57:=by
      intro k
      induction k with
      | zero=> decide
      | succ k ih =>
        rw [rank1462Back]
        -- every result of find? is a member of the allowed list
        cases hf:rank1462Allowed.reverse.find? (fun s=>s+2≤rank1462Back k) with
        | none => simp
        | some d =>
          have hm: d∈rank1462Allowed.reverse:=List.mem_of_find?_eq_some hf
          have hU:d∈rank1462U:=by simpa [rank1462U] using hm
          have h:∀ y∈rank1462U,y≤57:=by decide +kernel
          simpa using h d hU
    exact rank1462_backward_local ⟨rank1462Back (h-1-(j+1)),by have:=hbound (h-1-(j+1));omega⟩ y hy hyy

theorem rank1462_front_bound (h:ℕ) (x:Fin h→ℕ) (hx:pack rank1462U h x):
    ∀ j:Fin h,rank1462UnconstrainedLo j.val≤x j := by
  intro j
  have hh:∀ k (hk:k<h),rank1462UnconstrainedLo k≤x ⟨k,hk⟩:=by
    intro k
    induction k with
    | zero =>
      intro hk
      have h:∀ y∈rank1462U,15≤y:=by decide +kernel
      exact h _ (hx.1 _)
    | succ k ih =>
      intro hk
      have hk':k<h:=by omega
      have hprev:=ih hk'
      have hgap:=hx.2 ⟨k,hk'⟩ ⟨k+1,hk⟩ (by exact Nat.lt_succ_self k)
      rw [rank1462UnconstrainedLo]
      exact rank1462_next_lower _ _ (hx.1 _) (by omega)
  exact hh j.val j.isLt

theorem rank1462_bounds (h:ℕ) (x:Fin h→ℕ) (hx:pack rank1462U h x):
    (∑ j:Fin h,rank1462Weight (rank1462Back (h-1-j.val)))≤∑ j,rank1462Weight (x j) ∧
      (∑ j,rank1462Weight (x j))≤∑ j:Fin h,rank1462Weight (rank1462UnconstrainedLo j.val):=by
  constructor <;> apply Finset.sum_le_sum <;> intro j hj
  · exact rank1462Weight_antitone (rank1462_back_bound h x hx j)
  · exact rank1462Weight_antitone (rank1462_front_bound h x hx j)

theorem rank1462_feasible_card (h:ℕ) (x:Fin h→ℕ) (hx:pack rank1462U h x):
    h≤18:=by
  by_contra! hh
  have hb:=rank1462_front_bound h x hx ⟨18,hh⟩
  change rank1462UnconstrainedLo 18≤x ⟨18,hh⟩ at hb
  have h' : 62<rank1462UnconstrainedLo 18:=by decide +kernel
  have hle:∀ d∈rank1462U,d≤62:=by decide +kernel
  have :=hle _ (hx.1 ⟨18,hh⟩)
  omega

theorem rank1462_only_counts (h:ℕ) (x:Fin h→ℕ) (hx:pack rank1462U h x)
    (hm:∑ j,rank1462Weight (x j)=rank1462Target):h=9∨h=10∨h=11∨h=12∨h=13 := by
  have hc:=rank1462_feasible_card h x hx
  have hh:=rank1462_bounds h x hx
  rw [hm] at hh
  have hf:∀ k:Fin 19, k.val≠9→k.val≠10→k.val≠11→k.val≠12→k.val≠13→
    (∑ j:Fin k.val,rank1462Weight (rank1462UnconstrainedLo j.val))<rank1462Target ∨
    rank1462Target<(∑ j:Fin k.val,rank1462Weight (rank1462Back (k.val-1-j.val))) := by decide +kernel
  by_contra! hn
  have hhf:=hf ⟨h,by omega⟩ hn.1 hn.2.1 hn.2.2.1 hn.2.2.2.1 hn.2.2.2.2
  change (∑ j:Fin h,rank1462Weight (rank1462UnconstrainedLo j.val))<rank1462Target ∨ rank1462Target<(∑ j:Fin h,rank1462Weight (rank1462Back (h-1-j.val))) at hhf
  rcases hhf with he|he
  · exact (not_lt_of_ge hh.2) he
  · exact (not_lt_of_ge hh.1) he
#print axioms rank1462_bounds
#print axioms rank1462_only_counts
end Erdos287
