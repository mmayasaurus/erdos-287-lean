import RankGreedyCertificate
import ComplementaryRankPair
import RankMenuAdjacency
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open GreedyPrefixPack

def rank1162D:ℕ:=591133442051411133755680800
def rank1162Target:ℤ:=375526051213254390075096573
def rank1162Allowed:List ℕ:=[12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 39, 45, 49, 50, 51, 55, 56, 57]
def rank1162U:Finset ℕ:=rank1162Allowed.toFinset
def rank1162Weight (d:ℕ):ℤ:=((rank1162D/(max 1 d):ℕ):ℤ)

/-- Earliest rank sequence with candidate d imposed at rank r.
If no site fits, the sentinel 100 propagates forward. -/
def rank1162Lo (r d:ℕ):ℕ→ℕ
  | 0 => if r=0 then d else 12
  | j+1 => if j+1=r then max d (rank1162Lo r d j+2)
    else rank1162Allowed.find? (fun y=>rank1162Lo r d j+2≤y) |>.getD 100

theorem rank1162Weight_antitone:Antitone rank1162Weight := by
  intro x y h
  unfold rank1162Weight
  exact_mod_cast Nat.div_le_div_left (max_le_max_left 1 h) (by omega : 0<max 1 x)

theorem rank1162_lo_first (r:Fin 18) (d:ℕ) (hd:d∈rank1162U):
    ∀ y∈rank1162U,(r.val=0→y=d)→ rank1162Lo r.val d 0≤y := by
  unfold rank1162Lo
  intro y hy h
  split
  · rw [h ‹_›]
  · have hh:∀ y∈rank1162U,12≤y:=by decide +kernel
    exact hh y hy

/-- All rank-local lower bounds are verified by finite arithmetic
over 19 ranks and 35 allowed sites. -/
def rank1162Next (z:ℕ):ℕ:=
  (rank1162Allowed.find? (fun y=>z+2≤y)).getD 100

theorem rank1162_next_small :
    ∀ z:Fin 70,∀ y∈rank1162U,z.val+2≤y →  rank1162Next z.val≤y := by decide +kernel

theorem rank1162_next_lower (z y:ℕ) (hy:y∈rank1162U) (hz:z+2≤y):
    rank1162Next z≤y := by
  have hb:∀ y∈rank1162U,y≤62:=by decide +kernel
  exact rank1162_next_small ⟨z,by have :=hb y hy;omega⟩ y hy hz

theorem rank1162_lo_step_finite (r:Fin 18) (d:ℕ) (hd:d∈rank1162U)
    (j:Fin 18) (hj:0<j.val) (y:ℕ) (hy:y∈rank1162U)
    (hprev:rank1162Lo r.val d (j.val-1)+2≤y) (he:j.val=r.val→y=d):
      rank1162Lo r.val d j.val≤y := by
  have hje:j.val=(j.val-1)+1:=by omega
  conv_lhs => rw [hje]
  simp only [rank1162Lo]
  by_cases h:j.val=r.val
  · rw [if_pos (by omega : j.val-1+1=r.val)]
    exact max_le (by rw [he h]) hprev
  · rw [if_neg (by omega : j.val-1+1≠r.val)]
    exact rank1162_next_lower _ y hy hprev


theorem rank1162_lo_bound (h:ℕ) (hh:h≤18) (r:Fin h) (d:ℕ) (hd:d∈rank1162U)
    (x:Fin h→ℕ) (hx:pack rank1162U h x) (he:x r=d) :
    ∀ j:Fin h,rank1162Lo r.val d j.val≤x j := by
  apply rank_lower_certificate rank1162U h x hx (rank1162Lo r.val d) r.val d r.isLt he
  · exact rank1162_lo_first ⟨r.val,by omega⟩ d hd
  · intro j hj hj0 y hy hprev heq
    exact rank1162_lo_step_finite ⟨r.val,by omega⟩ d hd ⟨j,by omega⟩ hj0 y hy hprev heq


def rank1162Menus15:List (List ℕ):=[[12], [14], [16], [18], [20], [22, 23], [24, 25], [26, 27], [28, 29], [30, 31], [32, 33], [34, 35, 39], [39, 45, 49], [45, 49, 50, 51, 55], [49, 50, 51, 55, 56, 57]]
theorem rank1162_bad15 :
    ∀ r:Fin 15,∀ d∈rank1162U,
      d∉rank1162Menus15[r.val]'(by simp [rank1162Menus15]) →
      (∑ j:Fin 15,rank1162Weight (rank1162Lo r.val d j.val))<rank1162Target ∨ d < rank1162Lo r.val d r.val ∨
      ∃ j:Fin 15,62<rank1162Lo r.val d j.val := by
  intro r
  fin_cases r <;> decide +kernel
theorem rank1162_actual_menus15 (x:Fin 15→ℕ) (hx:pack rank1162U 15 x)
    (hm:rank1162Target≤∑ j,rank1162Weight (x j)) :
    ∀ r:Fin 15,x r∈rank1162Menus15[r.val]'(by simp [rank1162Menus15]) := by
  intro r
  by_contra hn
  have hdom:=rank1162_lo_bound 15 (by decide) r (x r) (hx.1 r) x hx rfl
  rcases rank1162_bad15 r (x r) (hx.1 r) hn with hh|hh|⟨j,hj⟩
  · exact rank_budget_position_excluded 15 x (fun j=>rank1162Lo r.val (x r) j.val)
      rank1162Weight rank1162Weight_antitone hdom rank1162Target hm hh
  · exact (not_lt_of_ge (hdom r)) hh
  · have hle:∀ d∈rank1162U,d≤62:=by decide +kernel
    have hh:=hle (x j) (hx.1 j)
    have :=hdom j
    omega
def rank1162Ref15 (j:Fin 15):ℕ:=(rank1162Menus15[j.val]'(by simp [rank1162Menus15])).headD 1

theorem rank1162_exclude15 (x:Fin 15→ℕ) (hx:pack rank1162U 15 x)
    (hm:∑ j,rank1162Weight (x j)=rank1162Target):False:=by
  have hmenu:=rank1162_actual_menus15 x hx hm.ge
  have hg:∀ j:Fin 15,j≠5→∀ d∈rank1162Menus15[j.val]'(by simp [rank1162Menus15]),
    (13450469579117:ℤ)∣rank1162Weight d-rank1162Weight (rank1162Ref15 j):=by decide +kernel
  have hd:=complementary_rank_filter x rank1162Ref15 rank1162Weight (5:Fin 15) 13450469579117 rank1162Target hm (fun j hj=>hg j hj (x j) (hmenu j))
  have hn:∀ d∈rank1162Menus15[5]'(by decide),
    ¬(13450469579117:ℤ)∣rank1162Target-rank1162Weight d-∑ j∈Finset.univ.erase (5:Fin 15),rank1162Weight (rank1162Ref15 j):=by decide +kernel
  exact hn (x 5) (hmenu 5) hd
#print axioms rank1162_actual_menus15
#print axioms rank1162_exclude15

def rank1162Menus16:List (List ℕ):=[[12, 13], [14, 15], [16, 17], [18, 19], [20, 21], [22, 23, 24], [24, 25, 26, 27], [26, 27, 28, 29], [28, 29, 30, 31], [30, 31, 32, 33, 34, 35], [32, 33, 34, 35, 39], [34, 35, 39, 45], [39, 45, 49], [45, 49, 50, 51], [49, 50, 51, 55], [51, 55, 56, 57]]
theorem rank1162_bad16 :
    ∀ r:Fin 16,∀ d∈rank1162U,
      d∉rank1162Menus16[r.val]'(by simp [rank1162Menus16]) →
      (∑ j:Fin 16,rank1162Weight (rank1162Lo r.val d j.val))<rank1162Target ∨ d < rank1162Lo r.val d r.val ∨
      ∃ j:Fin 16,62<rank1162Lo r.val d j.val := by
  intro r
  fin_cases r <;> decide +kernel
theorem rank1162_actual_menus16 (x:Fin 16→ℕ) (hx:pack rank1162U 16 x)
    (hm:rank1162Target≤∑ j,rank1162Weight (x j)) :
    ∀ r:Fin 16,x r∈rank1162Menus16[r.val]'(by simp [rank1162Menus16]) := by
  intro r
  by_contra hn
  have hdom:=rank1162_lo_bound 16 (by decide) r (x r) (hx.1 r) x hx rfl
  rcases rank1162_bad16 r (x r) (hx.1 r) hn with hh|hh|⟨j,hj⟩
  · exact rank_budget_position_excluded 16 x (fun j=>rank1162Lo r.val (x r) j.val)
      rank1162Weight rank1162Weight_antitone hdom rank1162Target hm hh
  · exact (not_lt_of_ge (hdom r)) hh
  · have hle:∀ d∈rank1162U,d≤62:=by decide +kernel
    have hh:=hle (x j) (hx.1 j)
    have :=hdom j
    omega
def rank1162Ref16 (j:Fin 16):ℕ:=(rank1162Menus16[j.val]'(by simp [rank1162Menus16])).headD 1

theorem rank1162_exclude16 (x:Fin 16→ℕ) (hx:pack rank1162U 16 x)
    (hm:∑ j,rank1162Weight (x j)=rank1162Target):False:=by
  have hmenu:=rank1162_actual_menus16 x hx hm.ge
  have hg:∀ j:Fin 16,j≠5→∀ d∈rank1162Menus16[j.val]'(by simp [rank1162Menus16]),
    (13450469579117:ℤ)∣rank1162Weight d-rank1162Weight (rank1162Ref16 j):=by decide +kernel
  have hd:=complementary_rank_filter x rank1162Ref16 rank1162Weight (5:Fin 16) 13450469579117 rank1162Target hm (fun j hj=>hg j hj (x j) (hmenu j))
  have hn:∀ d∈rank1162Menus16[5]'(by decide),
    ¬(13450469579117:ℤ)∣rank1162Target-rank1162Weight d-∑ j∈Finset.univ.erase (5:Fin 16),rank1162Weight (rank1162Ref16 j):=by decide +kernel
  exact hn (x 5) (hmenu 5) hd
#print axioms rank1162_actual_menus16
#print axioms rank1162_exclude16

def rank1162Menus17:List (List ℕ):=[[12, 13], [14, 15], [16, 17, 18], [18, 19, 20], [20, 21, 22, 23], [22, 23, 24, 25], [24, 25, 26, 27], [26, 27, 28, 29], [28, 29, 30, 31], [30, 31, 32, 33], [32, 33, 34, 35], [34, 35, 39], [39, 45], [45, 49], [49, 50, 51], [51, 55], [55, 56, 57]]
theorem rank1162_bad17 :
    ∀ r:Fin 17,∀ d∈rank1162U,
      d∉rank1162Menus17[r.val]'(by simp [rank1162Menus17]) →
      (∑ j:Fin 17,rank1162Weight (rank1162Lo r.val d j.val))<rank1162Target ∨ d < rank1162Lo r.val d r.val ∨
      ∃ j:Fin 17,62<rank1162Lo r.val d j.val := by
  intro r
  fin_cases r <;> decide +kernel
theorem rank1162_actual_menus17 (x:Fin 17→ℕ) (hx:pack rank1162U 17 x)
    (hm:rank1162Target≤∑ j,rank1162Weight (x j)) :
    ∀ r:Fin 17,x r∈rank1162Menus17[r.val]'(by simp [rank1162Menus17]) := by
  intro r
  by_contra hn
  have hdom:=rank1162_lo_bound 17 (by decide) r (x r) (hx.1 r) x hx rfl
  rcases rank1162_bad17 r (x r) (hx.1 r) hn with hh|hh|⟨j,hj⟩
  · exact rank_budget_position_excluded 17 x (fun j=>rank1162Lo r.val (x r) j.val)
      rank1162Weight rank1162Weight_antitone hdom rank1162Target hm hh
  · exact (not_lt_of_ge (hdom r)) hh
  · have hle:∀ d∈rank1162U,d≤62:=by decide +kernel
    have hh:=hle (x j) (hx.1 j)
    have :=hdom j
    omega
def rank1162Ref17 (j:Fin 17):ℕ:=(rank1162Menus17[j.val]'(by simp [rank1162Menus17])).headD 1

def rank1162UnaryMod (i:Fin 17):ℤ:=([584803025179, 584803025179, 584803025179, 584803025179, 584803025179, 584803025179, 584803025179, 584803025179, 584803025179, 584803025179, 584803025179, 584803025179, 584803025179, 584803025179, 584803025179, 584803025179, 584803025179]:List ℤ)[i.val]'(by simpa using i.isLt)
def rank1162Menu (i:Fin 17):List ℕ:=rank1162Menus17[i.val]'(by simp [rank1162Menus17])
theorem rank1162_unary_all_pass:
    ∀ i:Fin 17,∀ d∈rank1162Menu i,
      rank1162UnaryMod i∣rank1162Target-rank1162Weight d-
        ∑ j∈Finset.univ.erase i,rank1162Weight (rank1162Ref17 j):=by decide +kernel
theorem rank1162_unary_moduli_valid:
    ∀ i j:Fin 17,j≠i→∀ d∈rank1162Menu j,
      rank1162UnaryMod i∣rank1162Weight d-rank1162Weight (rank1162Ref17 j):=by decide +kernel
theorem rank1162_adj_all_pass:
    ∀ i:Fin 17,∀ d∈rank1162Menu i,
      (if hi:0 < i.val then ∃ e∈rank1162Menu ⟨i.val-1,by omega⟩,e+2≤d else True) ∧
      (if hi:i.val+1<17 then ∃ e∈rank1162Menu ⟨i.val+1,hi⟩,d+2≤e else True):=by
  intro i;fin_cases i <;> decide +kernel
theorem rank1162_exclude17 (x:Fin 17→ℕ) (hx:pack rank1162U 17 x)
    (hm:∑ j,rank1162Weight (x j)=rank1162Target):False:=by
  have hmenu:=rank1162_actual_menus17 x hx hm.ge
  have hg:∀ j:Fin 17,j∉({8,9}:Finset (Fin 17))→∀ d∈rank1162Menu j,
    (18128893780549:ℤ)∣rank1162Weight d-rank1162Weight (rank1162Ref17 j):=by decide +kernel
  have hd:=complement_block_lattice ({8,9}:Finset (Fin 17)) x rank1162Ref17 rank1162Weight 18128893780549 rank1162Target hm
    (fun j hj=>hg j hj (x j) (hmenu j))
  rw [Finset.sum_insert (by decide : (8:Fin 17)∉({9}:Finset (Fin 17))),Finset.sum_singleton] at hd
  have hn:∀ d∈rank1162Menu 8,∀ e∈rank1162Menu 9,
    ¬(18128893780549:ℤ)∣rank1162Target-(rank1162Weight d+rank1162Weight e)-
      ∑ j∈Finset.univ\({8,9}:Finset (Fin 17)),rank1162Weight (rank1162Ref17 j):=by decide +kernel
  exact hn (x 8) (hmenu 8) (x 9) (hmenu 9) hd
#print axioms rank1162_unary_all_pass
#print axioms rank1162_unary_moduli_valid
#print axioms rank1162_adj_all_pass
#print axioms rank1162_actual_menus17
#print axioms rank1162_exclude17
end Erdos287
