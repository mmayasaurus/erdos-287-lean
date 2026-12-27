import Rank1168ActualMenus
open scoped BigOperators
namespace Erdos287
open GreedyPrefixPack
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- Generic local certificate for latest feasible coordinates. -/
theorem rank_upper_certificate (U:Finset ℕ) (h:ℕ) (x:Fin h→ℕ) (hx:pack U h x)
    (hi:ℕ→ℕ) (hlast:∀ y∈U,y≤hi (h-1))
    (hstep:∀ j, j+1<h →∀ y∈U,y+2≤hi (j+1)→y≤hi j) :
    ∀ j:Fin h,x j≤hi j.val := by
  intro j
  have hh:∀ k (hk:k<h),x ⟨h-1-k,by omega⟩≤hi (h-1-k) := by
    intro k
    induction k with
    | zero => intro hk; exact hlast _ (hx.1 _)
    | succ k ih =>
      intro hk
      have hk':k<h:=by omega
      have hprev:=ih hk'
      have hindex:h-1-(k+1)+1=h-1-k:=by omega
      have he:=hx.2 ⟨h-1-(k+1),by omega⟩ ⟨h-1-k,by omega⟩ (by change h-1-(k+1)<h-1-k;omega)
      apply hstep _ (by omega) _ (hx.1 _)
      rw [hindex]
      exact he.trans hprev
  have hidx:h-1-(h-1-j.val)=j.val:=by omega
  have hh' := hh (h-1-j.val) (by omega)
  simpa only [hidx] using hh'

def rank1168UnconstrainedLo:ℕ→ℕ
  | 0=>12
  | j+1=>rank1168Next (rank1168UnconstrainedLo j)

def rank1168Back:ℕ→ℕ
  | 0=>65
  | j+1=>(rank1168Allowed.reverse.find? (fun y=>y+2≤rank1168Back j)).getD 0

theorem rank1168_backward_local :
    ∀ z:Fin 70,∀ y∈rank1168U,y+2≤z.val→
      y≤(rank1168Allowed.reverse.find? (fun s=>s+2≤z.val)).getD 0 := by decide +kernel

theorem rank1168_back_bound (h:ℕ) (x:Fin h→ℕ) (hx:pack rank1168U h x):
    ∀ j:Fin h,x j≤rank1168Back (h-1-j.val) := by
  apply rank_upper_certificate rank1168U h x hx (fun j=>rank1168Back (h-1-j))
  · intro y hy
    simp only [Nat.sub_self,rank1168Back]
    have h:∀ y∈rank1168U,y≤65:=by decide +kernel
    exact h y hy
  · intro j hj y hy hyy
    have he:h-1-j=(h-1-(j+1))+1:=by omega
    rw [he,rank1168Back]
    have hbound:∀ k,rank1168Back k≤65:=by
      intro k
      induction k with
      | zero=> decide
      | succ k ih =>
        rw [rank1168Back]
        -- every result of find? is a member of the allowed list
        cases hf:rank1168Allowed.reverse.find? (fun s=>s+2≤rank1168Back k) with
        | none => simp
        | some d =>
          have hm: d∈rank1168Allowed.reverse:=List.mem_of_find?_eq_some hf
          have hU:d∈rank1168U:=by simpa [rank1168U] using hm
          have h:∀ y∈rank1168U,y≤65:=by decide +kernel
          simpa using h d hU
    exact rank1168_backward_local ⟨rank1168Back (h-1-(j+1)),by have:=hbound (h-1-(j+1));omega⟩ y hy hyy

theorem rank1168_front_bound (h:ℕ) (x:Fin h→ℕ) (hx:pack rank1168U h x):
    ∀ j:Fin h,rank1168UnconstrainedLo j.val≤x j := by
  intro j
  have hh:∀ k (hk:k<h),rank1168UnconstrainedLo k≤x ⟨k,hk⟩:=by
    intro k
    induction k with
    | zero =>
      intro hk
      have h:∀ y∈rank1168U,12≤y:=by decide +kernel
      exact h _ (hx.1 _)
    | succ k ih =>
      intro hk
      have hk':k<h:=by omega
      have hprev:=ih hk'
      have hgap:=hx.2 ⟨k,hk'⟩ ⟨k+1,hk⟩ (by exact Nat.lt_succ_self k)
      rw [rank1168UnconstrainedLo]
      exact rank1168_next_lower _ _ (hx.1 _) (by omega)
  exact hh j.val j.isLt

theorem rank1168_bounds (h:ℕ) (x:Fin h→ℕ) (hx:pack rank1168U h x):
    (∑ j:Fin h,rank1168Weight (rank1168Back (h-1-j.val)))≤∑ j,rank1168Weight (x j) ∧
      (∑ j,rank1168Weight (x j))≤∑ j:Fin h,rank1168Weight (rank1168UnconstrainedLo j.val):=by
  constructor <;> apply Finset.sum_le_sum <;> intro j hj
  · exact rank1168Weight_antitone (rank1168_back_bound h x hx j)
  · exact rank1168Weight_antitone (rank1168_front_bound h x hx j)

theorem rank1168_feasible_card (h:ℕ) (x:Fin h→ℕ) (hx:pack rank1168U h x):
    h≤20:=by
  by_contra! hh
  have hb:=rank1168_front_bound h x hx ⟨20,hh⟩
  change rank1168UnconstrainedLo 20≤x ⟨20,hh⟩ at hb
  have h' : 68<rank1168UnconstrainedLo 20:=by decide +kernel
  have hle:∀ d∈rank1168U,d≤68:=by decide +kernel
  have :=hle _ (hx.1 ⟨20,hh⟩)
  omega

theorem rank1168_only_counts (h:ℕ) (x:Fin h→ℕ) (hx:pack rank1168U h x)
    (hm:∑ j,rank1168Weight (x j)=rank1168Target):h=19∨h=20 := by
  have hc:=rank1168_feasible_card h x hx
  have hh:=rank1168_bounds h x hx
  rw [hm] at hh
  have hf:∀ k:Fin 21, k.val≠19→k.val≠20→
    (∑ j:Fin k.val,rank1168Weight (rank1168UnconstrainedLo j.val))<rank1168Target ∨
    rank1168Target<(∑ j:Fin k.val,rank1168Weight (rank1168Back (k.val-1-j.val))) := by decide +kernel
  by_contra! hn
  have hhf:=hf ⟨h,by omega⟩ hn.1 hn.2
  change (∑ j:Fin h,rank1168Weight (rank1168UnconstrainedLo j.val))<rank1168Target ∨ rank1168Target<(∑ j:Fin h,rank1168Weight (rank1168Back (h-1-j.val))) at hhf
  rcases hhf with he|he
  · exact (not_lt_of_ge hh.2) he
  · exact (not_lt_of_ge hh.1) he
#print axioms rank1168_bounds
#print axioms rank1168_only_counts
end Erdos287
