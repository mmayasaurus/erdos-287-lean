import RankGreedyCertificate
import ComplementaryRankAffine
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open GreedyPrefixPack

def rank1163D:ℕ:=591133442051411133755680800
def rank1163Target:ℤ:=384909121722006947753758173
def rank1163Allowed:List ℕ:=[12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 39, 45, 49, 50, 51, 55, 56, 57]
def rank1163U:Finset ℕ:=rank1163Allowed.toFinset
def rank1163Weight (d:ℕ):ℤ:=((rank1163D/(max 1 d):ℕ):ℤ)

/-- Earliest rank sequence with candidate d imposed at rank r.
If no site fits, the sentinel 100 propagates forward. -/
def rank1163Lo (r d:ℕ):ℕ→ℕ
  | 0 => if r=0 then d else 12
  | j+1 => if j+1=r then max d (rank1163Lo r d j+2)
    else rank1163Allowed.find? (fun y=>rank1163Lo r d j+2≤y) |>.getD 100

theorem rank1163Weight_antitone:Antitone rank1163Weight := by
  intro x y h
  unfold rank1163Weight
  exact_mod_cast Nat.div_le_div_left (max_le_max_left 1 h) (by omega : 0<max 1 x)

theorem rank1163_lo_first (r:Fin 18) (d:ℕ) (hd:d∈rank1163U):
    ∀ y∈rank1163U,(r.val=0→y=d)→ rank1163Lo r.val d 0≤y := by
  unfold rank1163Lo
  intro y hy h
  split
  · rw [h ‹_›]
  · have hh:∀ y∈rank1163U,12≤y:=by decide +kernel
    exact hh y hy

/-- All rank-local lower bounds are verified by finite arithmetic
over 19 ranks and 35 allowed sites. -/
def rank1163Next (z:ℕ):ℕ:=
  (rank1163Allowed.find? (fun y=>z+2≤y)).getD 100

theorem rank1163_next_small :
    ∀ z:Fin 70,∀ y∈rank1163U,z.val+2≤y →  rank1163Next z.val≤y := by decide +kernel

theorem rank1163_next_lower (z y:ℕ) (hy:y∈rank1163U) (hz:z+2≤y):
    rank1163Next z≤y := by
  have hb:∀ y∈rank1163U,y≤63:=by decide +kernel
  exact rank1163_next_small ⟨z,by have :=hb y hy;omega⟩ y hy hz

theorem rank1163_lo_step_finite (r:Fin 18) (d:ℕ) (hd:d∈rank1163U)
    (j:Fin 18) (hj:0<j.val) (y:ℕ) (hy:y∈rank1163U)
    (hprev:rank1163Lo r.val d (j.val-1)+2≤y) (he:j.val=r.val→y=d):
      rank1163Lo r.val d j.val≤y := by
  have hje:j.val=(j.val-1)+1:=by omega
  conv_lhs => rw [hje]
  simp only [rank1163Lo]
  by_cases h:j.val=r.val
  · rw [if_pos (by omega : j.val-1+1=r.val)]
    exact max_le (by rw [he h]) hprev
  · rw [if_neg (by omega : j.val-1+1≠r.val)]
    exact rank1163_next_lower _ y hy hprev


theorem rank1163_lo_bound (h:ℕ) (hh:h≤18) (r:Fin h) (d:ℕ) (hd:d∈rank1163U)
    (x:Fin h→ℕ) (hx:pack rank1163U h x) (he:x r=d) :
    ∀ j:Fin h,rank1163Lo r.val d j.val≤x j := by
  apply rank_lower_certificate rank1163U h x hx (rank1163Lo r.val d) r.val d r.isLt he
  · exact rank1163_lo_first ⟨r.val,by omega⟩ d hd
  · intro j hj hj0 y hy hprev heq
    exact rank1163_lo_step_finite ⟨r.val,by omega⟩ d hd ⟨j,by omega⟩ hj0 y hy hprev heq

def rank1163Menus16:List (List ℕ):=[[12], [14], [16], [18, 19], [20, 21], [22, 23], [24, 25], [26, 27], [28, 29], [30, 31], [32, 33, 34, 35], [34, 35, 39], [39, 45, 49], [45, 49, 50, 51], [49, 50, 51, 55], [51, 55, 56, 57]]
theorem rank1163_bad16 :
    ∀ r:Fin 16,∀ d∈rank1163U,
      d∉rank1163Menus16[r.val]'(by simp [rank1163Menus16]) →
      (∑ j:Fin 16,rank1163Weight (rank1163Lo r.val d j.val))<rank1163Target ∨ d < rank1163Lo r.val d r.val ∨
      ∃ j:Fin 16,63<rank1163Lo r.val d j.val := by
  intro r
  fin_cases r <;> decide +kernel

theorem rank1163_actual_menus16 (x:Fin 16→ℕ) (hx:pack rank1163U 16 x)
    (hm:rank1163Target≤∑ j,rank1163Weight (x j)) :
    ∀ r:Fin 16,x r∈rank1163Menus16[r.val]'(by simp [rank1163Menus16]) := by
  intro r
  by_contra hn
  have hdom:=rank1163_lo_bound 16 (by decide) r (x r) (hx.1 r) x hx rfl
  rcases rank1163_bad16 r (x r) (hx.1 r) hn with hh|hh|⟨j,hj⟩
  · exact rank_budget_position_excluded 16 x (fun j=>rank1163Lo r.val (x r) j.val)
      rank1163Weight rank1163Weight_antitone hdom rank1163Target hm hh
  · exact (not_lt_of_ge (hdom r)) hh
  · have hle:∀ d∈rank1163U,d≤63:=by decide +kernel
    have hh:=hle (x j) (hx.1 j)
    have :=hdom j
    omega

def rank1163Ref16 (j:Fin 16):ℕ:=(rank1163Menus16[j.val]'(by simp [rank1163Menus16])).headD 1

theorem rank1163_complement16 (x:Fin 16→ℕ) (hx:pack rank1163U 16 x)
    (hm:∑ j,rank1163Weight (x j)=rank1163Target):False:=by
  have hmenu:=rank1163_actual_menus16 x hx hm.ge
  have hg:∀ j:Fin 16,j≠5→∀ d∈rank1163Menus16[j.val]'(by simp [rank1163Menus16]),
    (13450469579117:ℤ)∣rank1163Weight d-rank1163Weight (rank1163Ref16 j):=by decide +kernel
  have hd:=complementary_rank_filter x rank1163Ref16 rank1163Weight (5:Fin 16) 13450469579117 rank1163Target hm (fun j hj=>hg j hj (x j) (hmenu j))
  have hn:∀ d∈rank1163Menus16[5]'(by decide),
    ¬(13450469579117:ℤ)∣rank1163Target-rank1163Weight d-∑ j∈Finset.univ.erase (5:Fin 16),rank1163Weight (rank1163Ref16 j):=by decide +kernel
  exact hn (x 5) (hmenu 5) hd

theorem rank1163_global_pass16:
    (584803025179:ℤ)∣rank1163Target-∑ j:Fin 16,rank1163Weight (rank1163Ref16 j) ∧
    (∀ j:Fin 16,∀ d∈rank1163Menus16[j.val]'(by simp [rank1163Menus16]),
      (584803025179:ℤ)∣rank1163Weight d-rank1163Weight (rank1163Ref16 j)) := by decide +kernel
#print axioms rank1163_actual_menus16
#print axioms rank1163_complement16
#print axioms rank1163_global_pass16

def rank1163Menus17:List (List ℕ):=[[12, 13], [14, 15], [16, 17], [18, 19], [20, 21, 22], [22, 23, 24], [24, 25, 26, 27], [26, 27, 28, 29], [28, 29, 30, 31], [30, 31, 32, 33], [32, 33, 34, 35], [34, 35, 39], [39, 45], [45, 49], [49, 50, 51], [51, 55], [55, 56, 57]]
theorem rank1163_bad17 :
    ∀ r:Fin 17,∀ d∈rank1163U,
      d∉rank1163Menus17[r.val]'(by simp [rank1163Menus17]) →
      (∑ j:Fin 17,rank1163Weight (rank1163Lo r.val d j.val))<rank1163Target ∨ d < rank1163Lo r.val d r.val ∨
      ∃ j:Fin 17,63<rank1163Lo r.val d j.val := by
  intro r
  fin_cases r <;> decide +kernel

theorem rank1163_actual_menus17 (x:Fin 17→ℕ) (hx:pack rank1163U 17 x)
    (hm:rank1163Target≤∑ j,rank1163Weight (x j)) :
    ∀ r:Fin 17,x r∈rank1163Menus17[r.val]'(by simp [rank1163Menus17]) := by
  intro r
  by_contra hn
  have hdom:=rank1163_lo_bound 17 (by decide) r (x r) (hx.1 r) x hx rfl
  rcases rank1163_bad17 r (x r) (hx.1 r) hn with hh|hh|⟨j,hj⟩
  · exact rank_budget_position_excluded 17 x (fun j=>rank1163Lo r.val (x r) j.val)
      rank1163Weight rank1163Weight_antitone hdom rank1163Target hm hh
  · exact (not_lt_of_ge (hdom r)) hh
  · have hle:∀ d∈rank1163U,d≤63:=by decide +kernel
    have hh:=hle (x j) (hx.1 j)
    have :=hdom j
    omega

def rank1163Ref17 (j:Fin 17):ℕ:=(rank1163Menus17[j.val]'(by simp [rank1163Menus17])).headD 1

theorem rank1163_complement17 (x:Fin 17→ℕ) (hx:pack rank1163U 17 x)
    (hm:∑ j,rank1163Weight (x j)=rank1163Target):False:=by
  have hmenu:=rank1163_actual_menus17 x hx hm.ge
  have hg:∀ j:Fin 17,j≠5→∀ d∈rank1163Menus17[j.val]'(by simp [rank1163Menus17]),
    (13450469579117:ℤ)∣rank1163Weight d-rank1163Weight (rank1163Ref17 j):=by decide +kernel
  have hd:=complementary_rank_filter x rank1163Ref17 rank1163Weight (5:Fin 17) 13450469579117 rank1163Target hm (fun j hj=>hg j hj (x j) (hmenu j))
  have hn:∀ d∈rank1163Menus17[5]'(by decide),
    ¬(13450469579117:ℤ)∣rank1163Target-rank1163Weight d-∑ j∈Finset.univ.erase (5:Fin 17),rank1163Weight (rank1163Ref17 j):=by decide +kernel
  exact hn (x 5) (hmenu 5) hd

theorem rank1163_global_pass17:
    (584803025179:ℤ)∣rank1163Target-∑ j:Fin 17,rank1163Weight (rank1163Ref17 j) ∧
    (∀ j:Fin 17,∀ d∈rank1163Menus17[j.val]'(by simp [rank1163Menus17]),
      (584803025179:ℤ)∣rank1163Weight d-rank1163Weight (rank1163Ref17 j)) := by decide +kernel
#print axioms rank1163_actual_menus17
#print axioms rank1163_complement17
#print axioms rank1163_global_pass17
end Erdos287
