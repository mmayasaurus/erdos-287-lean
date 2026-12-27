import RankGreedyCertificate
import ComplementaryRankPair
import RankMenuAdjacency
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open GreedyPrefixPack

def rank1262D:ℕ:=591133442051411133755680800
def rank1262Target:ℤ:=321786647390398832460943773
def rank1262Allowed:List ℕ:=[13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 39, 45, 49, 50, 51, 55, 56, 57]
def rank1262U:Finset ℕ:=rank1262Allowed.toFinset
def rank1262Weight (d:ℕ):ℤ:=((rank1262D/(max 1 d):ℕ):ℤ)

/-- Earliest rank sequence with candidate d imposed at rank r.
If no site fits, the sentinel 100 propagates forward. -/
def rank1262Lo (r d:ℕ):ℕ→ℕ
  | 0 => if r=0 then d else 13
  | j+1 => if j+1=r then max d (rank1262Lo r d j+2)
    else rank1262Allowed.find? (fun y=>rank1262Lo r d j+2≤y) |>.getD 100

theorem rank1262Weight_antitone:Antitone rank1262Weight := by
  intro x y h
  unfold rank1262Weight
  exact_mod_cast Nat.div_le_div_left (max_le_max_left 1 h) (by omega : 0<max 1 x)

theorem rank1262_lo_first (r:Fin 18) (d:ℕ) (hd:d∈rank1262U):
    ∀ y∈rank1262U,(r.val=0→y=d)→ rank1262Lo r.val d 0≤y := by
  unfold rank1262Lo
  intro y hy h
  split
  · rw [h ‹_›]
  · have hh:∀ y∈rank1262U,13≤y:=by decide +kernel
    exact hh y hy

/-- All rank-local lower bounds are verified by finite arithmetic
over 19 ranks and 35 allowed sites. -/
def rank1262Next (z:ℕ):ℕ:=
  (rank1262Allowed.find? (fun y=>z+2≤y)).getD 100

theorem rank1262_next_small :
    ∀ z:Fin 70,∀ y∈rank1262U,z.val+2≤y →  rank1262Next z.val≤y := by decide +kernel

theorem rank1262_next_lower (z y:ℕ) (hy:y∈rank1262U) (hz:z+2≤y):
    rank1262Next z≤y := by
  have hb:∀ y∈rank1262U,y≤62:=by decide +kernel
  exact rank1262_next_small ⟨z,by have :=hb y hy;omega⟩ y hy hz

theorem rank1262_lo_step_finite (r:Fin 18) (d:ℕ) (hd:d∈rank1262U)
    (j:Fin 18) (hj:0<j.val) (y:ℕ) (hy:y∈rank1262U)
    (hprev:rank1262Lo r.val d (j.val-1)+2≤y) (he:j.val=r.val→y=d):
      rank1262Lo r.val d j.val≤y := by
  have hje:j.val=(j.val-1)+1:=by omega
  conv_lhs => rw [hje]
  simp only [rank1262Lo]
  by_cases h:j.val=r.val
  · rw [if_pos (by omega : j.val-1+1=r.val)]
    exact max_le (by rw [he h]) hprev
  · rw [if_neg (by omega : j.val-1+1≠r.val)]
    exact rank1262_next_lower _ y hy hprev


theorem rank1262_lo_bound (h:ℕ) (hh:h≤18) (r:Fin h) (d:ℕ) (hd:d∈rank1262U)
    (x:Fin h→ℕ) (hx:pack rank1262U h x) (he:x r=d) :
    ∀ j:Fin h,rank1262Lo r.val d j.val≤x j := by
  apply rank_lower_certificate rank1262U h x hx (rank1262Lo r.val d) r.val d r.isLt he
  · exact rank1262_lo_first ⟨r.val,by omega⟩ d hd
  · intro j hj hj0 y hy hprev heq
    exact rank1262_lo_step_finite ⟨r.val,by omega⟩ d hd ⟨j,by omega⟩ hj0 y hy hprev heq



def rank1262Menus12:List (List ℕ):=[[13], [15], [17], [19], [21], [23], [25], [27], [29], [31], [33, 34], [35, 39]]
theorem rank1262_bad12 :
    ∀ r:Fin 12,∀ d∈rank1262U,
      d∉rank1262Menus12[r.val]'(by simp [rank1262Menus12]) →
      (∑ j:Fin 12,rank1262Weight (rank1262Lo r.val d j.val))<rank1262Target ∨ d < rank1262Lo r.val d r.val ∨
      ∃ j:Fin 12,62<rank1262Lo r.val d j.val := by
  intro r
  fin_cases r <;> decide +kernel
theorem rank1262_actual_menus12 (x:Fin 12→ℕ) (hx:pack rank1262U 12 x)
    (hm:rank1262Target≤∑ j,rank1262Weight (x j)) :
    ∀ r:Fin 12,x r∈rank1262Menus12[r.val]'(by simp [rank1262Menus12]) := by
  intro r
  by_contra hn
  have hdom:=rank1262_lo_bound 12 (by decide) r (x r) (hx.1 r) x hx rfl
  rcases rank1262_bad12 r (x r) (hx.1 r) hn with hh|hh|⟨j,hj⟩
  · exact rank_budget_position_excluded 12 x (fun j=>rank1262Lo r.val (x r) j.val)
      rank1262Weight rank1262Weight_antitone hdom rank1262Target hm hh
  · exact (not_lt_of_ge (hdom r)) hh
  · have hle:∀ d∈rank1262U,d≤62:=by decide +kernel
    have hh:=hle (x j) (hx.1 j)
    have :=hdom j
    omega
def rank1262Ref12 (j:Fin 12):ℕ:=(rank1262Menus12[j.val]'(by simp [rank1262Menus12])).headD 1
def rank1262Menu12 (j:Fin 12):List ℕ:=rank1262Menus12[j.val]'(by simp [rank1262Menus12])

theorem rank1262_exclude12 (x:Fin 12→ℕ) (hx:pack rank1262U 12 x)
    (hm:∑ j,rank1262Weight (x j)=rank1262Target):False:=by
  have hmenu:=rank1262_actual_menus12 x hx hm.ge
  let A:Finset (Fin 12):=∅
  have hg:∀ j:Fin 12,j∉A→∀ d∈rank1262Menu12 j,
    (1157927253239723284080:ℤ)∣rank1262Weight d-rank1262Weight (rank1262Ref12 j):=by decide +kernel
  have hd:=complement_block_lattice A x rank1262Ref12 rank1262Weight 1157927253239723284080 rank1262Target hm
    (fun j hj=>hg j hj (x j) (hmenu j))
  have hn:¬(1157927253239723284080:ℤ)∣rank1262Target-0-∑ j∈Finset.univ\A,rank1262Weight (rank1262Ref12 j):=by decide +kernel
  exact hn (by simpa [A] using hd)
#print axioms rank1262_actual_menus12
#print axioms rank1262_exclude12

def rank1262Menus13:List (List ℕ):=[[13], [15, 16], [17, 18], [19, 20], [21, 22, 23], [23, 24, 25], [25, 26, 27], [27, 28, 29, 30, 31], [29, 30, 31, 32, 33], [31, 32, 33, 34, 35, 39], [33, 34, 35, 39, 45, 49, 50, 51], [35, 39, 45, 49, 50, 51, 55], [39, 45, 49, 50, 51, 55, 56, 57]]
theorem rank1262_bad13 :
    ∀ r:Fin 13,∀ d∈rank1262U,
      d∉rank1262Menus13[r.val]'(by simp [rank1262Menus13]) →
      (∑ j:Fin 13,rank1262Weight (rank1262Lo r.val d j.val))<rank1262Target ∨ d < rank1262Lo r.val d r.val ∨
      ∃ j:Fin 13,62<rank1262Lo r.val d j.val := by
  intro r
  fin_cases r <;> decide +kernel
theorem rank1262_actual_menus13 (x:Fin 13→ℕ) (hx:pack rank1262U 13 x)
    (hm:rank1262Target≤∑ j,rank1262Weight (x j)) :
    ∀ r:Fin 13,x r∈rank1262Menus13[r.val]'(by simp [rank1262Menus13]) := by
  intro r
  by_contra hn
  have hdom:=rank1262_lo_bound 13 (by decide) r (x r) (hx.1 r) x hx rfl
  rcases rank1262_bad13 r (x r) (hx.1 r) hn with hh|hh|⟨j,hj⟩
  · exact rank_budget_position_excluded 13 x (fun j=>rank1262Lo r.val (x r) j.val)
      rank1262Weight rank1262Weight_antitone hdom rank1262Target hm hh
  · exact (not_lt_of_ge (hdom r)) hh
  · have hle:∀ d∈rank1262U,d≤62:=by decide +kernel
    have hh:=hle (x j) (hx.1 j)
    have :=hdom j
    omega
def rank1262Ref13 (j:Fin 13):ℕ:=(rank1262Menus13[j.val]'(by simp [rank1262Menus13])).headD 1
def rank1262Menu13 (j:Fin 13):List ℕ:=rank1262Menus13[j.val]'(by simp [rank1262Menus13])

theorem rank1262_exclude13 (x:Fin 13→ℕ) (hx:pack rank1262U 13 x)
    (hm:∑ j,rank1262Weight (x j)=rank1262Target):False:=by
  have hmenu:=rank1262_actual_menus13 x hx hm.ge
  let A:Finset (Fin 13):={4,5}
  have hg:∀ j:Fin 13,j∉A→∀ d∈rank1262Menu13 j,
    (13450469579117:ℤ)∣rank1262Weight d-rank1262Weight (rank1262Ref13 j):=by decide +kernel
  have hd:=complement_block_lattice A x rank1262Ref13 rank1262Weight 13450469579117 rank1262Target hm
    (fun j hj=>hg j hj (x j) (hmenu j))
  have he:(∑ j∈A,rank1262Weight (x j))=rank1262Weight (x 4)+rank1262Weight (x 5):=by simp [A,Finset.sum_insert,add_assoc]
  rw [he] at hd
  have hn:∀ d∈rank1262Menu13 4,∀ e∈rank1262Menu13 5,¬(13450469579117:ℤ)∣rank1262Target-(rank1262Weight d+rank1262Weight e)-∑ j∈Finset.univ\A,rank1262Weight (rank1262Ref13 j):=by decide +kernel
  exact hn (x 4) (hmenu 4) (x 5) (hmenu 5) hd
#print axioms rank1262_actual_menus13
#print axioms rank1262_exclude13

def rank1262Menus14:List (List ℕ):=[[13, 14], [15, 16, 17], [17, 18, 19], [19, 20, 21, 22], [21, 22, 23, 24, 25], [23, 24, 25, 26, 27], [25, 26, 27, 28, 29, 30], [27, 28, 29, 30, 31, 32, 33], [29, 30, 31, 32, 33, 34, 35, 39], [31, 32, 33, 34, 35, 39, 45], [33, 34, 35, 39, 45, 49], [35, 39, 45, 49, 50, 51], [39, 45, 49, 50, 51, 55], [45, 49, 50, 51, 55, 56, 57]]
theorem rank1262_bad14 :
    ∀ r:Fin 14,∀ d∈rank1262U,
      d∉rank1262Menus14[r.val]'(by simp [rank1262Menus14]) →
      (∑ j:Fin 14,rank1262Weight (rank1262Lo r.val d j.val))<rank1262Target ∨ d < rank1262Lo r.val d r.val ∨
      ∃ j:Fin 14,62<rank1262Lo r.val d j.val := by
  intro r
  fin_cases r <;> decide +kernel
theorem rank1262_actual_menus14 (x:Fin 14→ℕ) (hx:pack rank1262U 14 x)
    (hm:rank1262Target≤∑ j,rank1262Weight (x j)) :
    ∀ r:Fin 14,x r∈rank1262Menus14[r.val]'(by simp [rank1262Menus14]) := by
  intro r
  by_contra hn
  have hdom:=rank1262_lo_bound 14 (by decide) r (x r) (hx.1 r) x hx rfl
  rcases rank1262_bad14 r (x r) (hx.1 r) hn with hh|hh|⟨j,hj⟩
  · exact rank_budget_position_excluded 14 x (fun j=>rank1262Lo r.val (x r) j.val)
      rank1262Weight rank1262Weight_antitone hdom rank1262Target hm hh
  · exact (not_lt_of_ge (hdom r)) hh
  · have hle:∀ d∈rank1262U,d≤62:=by decide +kernel
    have hh:=hle (x j) (hx.1 j)
    have :=hdom j
    omega
def rank1262Ref14 (j:Fin 14):ℕ:=(rank1262Menus14[j.val]'(by simp [rank1262Menus14])).headD 1
def rank1262Menu14 (j:Fin 14):List ℕ:=rank1262Menus14[j.val]'(by simp [rank1262Menus14])

theorem rank1262_exclude14 (x:Fin 14→ℕ) (hx:pack rank1262U 14 x)
    (hm:∑ j,rank1262Weight (x j)=rank1262Target):False:=by
  have hmenu:=rank1262_actual_menus14 x hx hm.ge
  let A:Finset (Fin 14):={4,5}
  have hg:∀ j:Fin 14,j∉A→∀ d∈rank1262Menu14 j,
    (13450469579117:ℤ)∣rank1262Weight d-rank1262Weight (rank1262Ref14 j):=by decide +kernel
  have hd:=complement_block_lattice A x rank1262Ref14 rank1262Weight 13450469579117 rank1262Target hm
    (fun j hj=>hg j hj (x j) (hmenu j))
  have he:(∑ j∈A,rank1262Weight (x j))=rank1262Weight (x 4)+rank1262Weight (x 5):=by simp [A,Finset.sum_insert,add_assoc]
  rw [he] at hd
  have hn:∀ d∈rank1262Menu14 4,∀ e∈rank1262Menu14 5,¬(13450469579117:ℤ)∣rank1262Target-(rank1262Weight d+rank1262Weight e)-∑ j∈Finset.univ\A,rank1262Weight (rank1262Ref14 j):=by decide +kernel
  exact hn (x 4) (hmenu 4) (x 5) (hmenu 5) hd
#print axioms rank1262_actual_menus14
#print axioms rank1262_exclude14

def rank1262Menus15:List (List ℕ):=[[13, 14, 15], [15, 16, 17], [17, 18, 19, 20], [19, 20, 21, 22, 23], [21, 22, 23, 24, 25, 26], [23, 24, 25, 26, 27, 28, 29], [25, 26, 27, 28, 29, 30, 31], [27, 28, 29, 30, 31, 32, 33], [29, 30, 31, 32, 33, 34, 35], [31, 32, 33, 34, 35, 39], [33, 34, 35, 39, 45], [35, 39, 45, 49], [39, 45, 49, 50, 51], [45, 49, 50, 51, 55], [49, 50, 51, 55, 56, 57]]
theorem rank1262_bad15 :
    ∀ r:Fin 15,∀ d∈rank1262U,
      d∉rank1262Menus15[r.val]'(by simp [rank1262Menus15]) →
      (∑ j:Fin 15,rank1262Weight (rank1262Lo r.val d j.val))<rank1262Target ∨ d < rank1262Lo r.val d r.val ∨
      ∃ j:Fin 15,62<rank1262Lo r.val d j.val := by
  intro r
  fin_cases r <;> decide +kernel
theorem rank1262_actual_menus15 (x:Fin 15→ℕ) (hx:pack rank1262U 15 x)
    (hm:rank1262Target≤∑ j,rank1262Weight (x j)) :
    ∀ r:Fin 15,x r∈rank1262Menus15[r.val]'(by simp [rank1262Menus15]) := by
  intro r
  by_contra hn
  have hdom:=rank1262_lo_bound 15 (by decide) r (x r) (hx.1 r) x hx rfl
  rcases rank1262_bad15 r (x r) (hx.1 r) hn with hh|hh|⟨j,hj⟩
  · exact rank_budget_position_excluded 15 x (fun j=>rank1262Lo r.val (x r) j.val)
      rank1262Weight rank1262Weight_antitone hdom rank1262Target hm hh
  · exact (not_lt_of_ge (hdom r)) hh
  · have hle:∀ d∈rank1262U,d≤62:=by decide +kernel
    have hh:=hle (x j) (hx.1 j)
    have :=hdom j
    omega
def rank1262Ref15 (j:Fin 15):ℕ:=(rank1262Menus15[j.val]'(by simp [rank1262Menus15])).headD 1
def rank1262Menu15 (j:Fin 15):List ℕ:=rank1262Menus15[j.val]'(by simp [rank1262Menus15])

theorem rank1262_exclude15 (x:Fin 15→ℕ) (hx:pack rank1262U 15 x)
    (hm:∑ j,rank1262Weight (x j)=rank1262Target):False:=by
  have hmenu:=rank1262_actual_menus15 x hx hm.ge
  let A:Finset (Fin 15):={3,4,5}
  have hg:∀ j:Fin 15,j∉A→∀ d∈rank1262Menu15 j,
    (13450469579117:ℤ)∣rank1262Weight d-rank1262Weight (rank1262Ref15 j):=by decide +kernel
  have hd:=complement_block_lattice A x rank1262Ref15 rank1262Weight 13450469579117 rank1262Target hm
    (fun j hj=>hg j hj (x j) (hmenu j))
  have he:(∑ j∈A,rank1262Weight (x j))=rank1262Weight (x 3)+rank1262Weight (x 4)+rank1262Weight (x 5):=by simp [A,Finset.sum_insert,add_assoc]
  rw [he] at hd
  have hn:∀ d∈rank1262Menu15 3,∀ e∈rank1262Menu15 4,∀ f∈rank1262Menu15 5,¬(13450469579117:ℤ)∣rank1262Target-(rank1262Weight d+rank1262Weight e+rank1262Weight f)-∑ j∈Finset.univ\A,rank1262Weight (rank1262Ref15 j):=by decide +kernel
  exact hn (x 3) (hmenu 3) (x 4) (hmenu 4) (x 5) (hmenu 5) hd
#print axioms rank1262_actual_menus15
#print axioms rank1262_exclude15

def rank1262Menus16:List (List ℕ):=[[13, 14, 15, 16], [15, 16, 17, 18, 19], [17, 18, 19, 20, 21], [19, 20, 21, 22, 23], [21, 22, 23, 24, 25], [23, 24, 25, 26, 27], [25, 26, 27, 28, 29], [27, 28, 29, 30, 31], [29, 30, 31, 32, 33], [31, 32, 33, 34, 35], [33, 34, 35, 39], [35, 39, 45], [39, 45, 49], [45, 49, 50, 51], [49, 50, 51, 55], [51, 55, 56, 57]]
theorem rank1262_bad16 :
    ∀ r:Fin 16,∀ d∈rank1262U,
      d∉rank1262Menus16[r.val]'(by simp [rank1262Menus16]) →
      (∑ j:Fin 16,rank1262Weight (rank1262Lo r.val d j.val))<rank1262Target ∨ d < rank1262Lo r.val d r.val ∨
      ∃ j:Fin 16,62<rank1262Lo r.val d j.val := by
  intro r
  fin_cases r <;> decide +kernel
theorem rank1262_actual_menus16 (x:Fin 16→ℕ) (hx:pack rank1262U 16 x)
    (hm:rank1262Target≤∑ j,rank1262Weight (x j)) :
    ∀ r:Fin 16,x r∈rank1262Menus16[r.val]'(by simp [rank1262Menus16]) := by
  intro r
  by_contra hn
  have hdom:=rank1262_lo_bound 16 (by decide) r (x r) (hx.1 r) x hx rfl
  rcases rank1262_bad16 r (x r) (hx.1 r) hn with hh|hh|⟨j,hj⟩
  · exact rank_budget_position_excluded 16 x (fun j=>rank1262Lo r.val (x r) j.val)
      rank1262Weight rank1262Weight_antitone hdom rank1262Target hm hh
  · exact (not_lt_of_ge (hdom r)) hh
  · have hle:∀ d∈rank1262U,d≤62:=by decide +kernel
    have hh:=hle (x j) (hx.1 j)
    have :=hdom j
    omega
def rank1262Ref16 (j:Fin 16):ℕ:=(rank1262Menus16[j.val]'(by simp [rank1262Menus16])).headD 1
def rank1262Menu16 (j:Fin 16):List ℕ:=rank1262Menus16[j.val]'(by simp [rank1262Menus16])

theorem rank1262_exclude16 (x:Fin 16→ℕ) (hx:pack rank1262U 16 x)
    (hm:∑ j,rank1262Weight (x j)=rank1262Target):False:=by
  have hmenu:=rank1262_actual_menus16 x hx hm.ge
  let A:Finset (Fin 16):={3,4,5}
  have hg:∀ j:Fin 16,j∉A→∀ d∈rank1262Menu16 j,
    (13450469579117:ℤ)∣rank1262Weight d-rank1262Weight (rank1262Ref16 j):=by decide +kernel
  have hd:=complement_block_lattice A x rank1262Ref16 rank1262Weight 13450469579117 rank1262Target hm
    (fun j hj=>hg j hj (x j) (hmenu j))
  have he:(∑ j∈A,rank1262Weight (x j))=rank1262Weight (x 3)+rank1262Weight (x 4)+rank1262Weight (x 5):=by simp [A,Finset.sum_insert,add_assoc]
  rw [he] at hd
  have hn:∀ d∈rank1262Menu16 3,∀ e∈rank1262Menu16 4,∀ f∈rank1262Menu16 5,¬(13450469579117:ℤ)∣rank1262Target-(rank1262Weight d+rank1262Weight e+rank1262Weight f)-∑ j∈Finset.univ\A,rank1262Weight (rank1262Ref16 j):=by decide +kernel
  exact hn (x 3) (hmenu 3) (x 4) (hmenu 4) (x 5) (hmenu 5) hd
#print axioms rank1262_actual_menus16
#print axioms rank1262_exclude16
end Erdos287
