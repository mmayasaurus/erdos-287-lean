import RankGreedyCertificate
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open GreedyPrefixPack

def rank1168Allowed:List ℕ:=[12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,39,45,49,50,51,55,56,57,63,64,65]
def rank1168U:Finset ℕ:=rank1168Allowed.toFinset
def rank1168Weight (d:ℕ):ℤ:=((rank1168D/(max 1 d):ℕ):ℤ)

/-- Earliest rank sequence with candidate d imposed at rank r.
If no site fits, the sentinel 100 propagates forward. -/
def rank1168Lo (r d:ℕ):ℕ→ℕ
  | 0 => if r=0 then d else 12
  | j+1 => if j+1=r then max d (rank1168Lo r d j+2)
    else rank1168Allowed.find? (fun y=>rank1168Lo r d j+2≤y) |>.getD 100

theorem rank1168Weight_antitone:Antitone rank1168Weight := by
  intro x y h
  unfold rank1168Weight
  exact_mod_cast Nat.div_le_div_left (max_le_max_left 1 h) (by omega : 0<max 1 x)

theorem rank1168_lo_first (r:Fin 19) (d:ℕ) (hd:d∈rank1168U):
    ∀ y∈rank1168U,(r.val=0→y=d)→ rank1168Lo r.val d 0≤y := by
  unfold rank1168Lo
  intro y hy h
  split
  · rw [h ‹_›]
  · have hh:∀ y∈rank1168U,12≤y:=by decide +kernel
    exact hh y hy

/-- All rank-local lower bounds are verified by finite arithmetic
over 19 ranks and 35 allowed sites. -/
def rank1168Next (z:ℕ):ℕ:=
  (rank1168Allowed.find? (fun y=>z+2≤y)).getD 100

theorem rank1168_next_small :
    ∀ z:Fin 70,∀ y∈rank1168U,z.val+2≤y →  rank1168Next z.val≤y := by decide +kernel

theorem rank1168_next_lower (z y:ℕ) (hy:y∈rank1168U) (hz:z+2≤y):
    rank1168Next z≤y := by
  have hb:∀ y∈rank1168U,y≤68:=by decide +kernel
  exact rank1168_next_small ⟨z,by have :=hb y hy;omega⟩ y hy hz

theorem rank1168_lo_step_finite (r:Fin 19) (d:ℕ) (hd:d∈rank1168U)
    (j:Fin 19) (hj:0<j.val) (y:ℕ) (hy:y∈rank1168U)
    (hprev:rank1168Lo r.val d (j.val-1)+2≤y) (he:j.val=r.val→y=d):
      rank1168Lo r.val d j.val≤y := by
  have hje:j.val=(j.val-1)+1:=by omega
  conv_lhs => rw [hje]
  simp only [rank1168Lo]
  by_cases h:j.val=r.val
  · rw [if_pos (by omega : j.val-1+1=r.val)]
    exact max_le (by rw [he h]) hprev
  · rw [if_neg (by omega : j.val-1+1≠r.val)]
    exact rank1168_next_lower _ y hy hprev

theorem rank1168_lo_bound (r:Fin 19) (d:ℕ) (hd:d∈rank1168U)
    (x:Fin 19→ℕ) (hx:pack rank1168U 19 x) (he:x r=d) :
    ∀ j:Fin 19,rank1168Lo r.val d j.val≤x j := by
  apply rank_lower_certificate rank1168U 19 x hx (rank1168Lo r.val d) r.val d r.isLt he
  · exact rank1168_lo_first r d hd
  · intro j hj hj0 y hy hprev heq
    exact rank1168_lo_step_finite r d hd ⟨j,hj⟩ hj0 y hy hprev heq

/-- The certified coordinate vector gives an upper bound on the
actual reciprocal hole mass. All excluded rank options fail it. -/
theorem rank1168_lo_bad_budget :
    ∀ r:Fin 19,∀ d∈rank1168U,
      d∉rank1168Menus[r.val]'(by simp [rank1168Menus]) →
      (∑ j:Fin 19,rank1168Weight (rank1168Lo r.val d j.val))<rank1168Target ∨ d < rank1168Lo r.val d r.val ∨
      ∃ j:Fin 19,68<rank1168Lo r.val d j.val := by
  intro r
  fin_cases r <;> decide +kernel

theorem rank1168_actual_menus (x:Fin 19→ℕ) (hx:pack rank1168U 19 x)
    (hm:rank1168Target≤∑ j,rank1168Weight (x j)) :
    ∀ r:Fin 19,x r∈rank1168Menus[r.val]'(by simp [rank1168Menus]) := by
  intro r
  by_contra hn
  have hdom:=rank1168_lo_bound r (x r) (hx.1 r) x hx rfl
  rcases rank1168_lo_bad_budget r (x r) (hx.1 r) hn with hh|hh|⟨j,hj⟩
  · exact rank_budget_position_excluded 19 x (fun j=>rank1168Lo r.val (x r) j.val)
      rank1168Weight rank1168Weight_antitone hdom rank1168Target hm hh
  · exact (not_lt_of_ge (hdom r)) hh
  · have hle:∀ d∈rank1168U,d≤68:=by decide +kernel
    have hh:=hle (x j) (hx.1 j)
    have :=hdom j
    omega

theorem rank1168_actual_pack_exclusion (x:Fin 19→ℕ) (hx:pack rank1168U 19 x)
    (hm:∑ j,((rank1168D/x j:ℕ):ℤ)=rank1168Target) : False := by
  have hpos:∀ d∈rank1168U,0<d:=by decide +kernel
  have he:(∑ j,rank1168Weight (x j))=∑ j,((rank1168D/x j:ℕ):ℤ):=by
    apply Finset.sum_congr rfl
    intro j hj
    unfold rank1168Weight
    rw [max_eq_right (hpos (x j) (hx.1 j))]
  exact rank1168_verified_menus_exclude x (rank1168_actual_menus x hx (by rw [he,hm])) hm
#print axioms rank1168_actual_menus
#print axioms rank1168_actual_pack_exclusion
end Erdos287
