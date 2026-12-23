module
public import SharpPeriodicCancellation
public import GroupCancellation
public import Mathlib.Tactic.NormNum
@[expose] public section
namespace Erdos287

def quad (a g h k : Nat) : List Nat := [a,a+g,a+g+h,a+g+h+k]
def loss (xs : List Nat) : Nat := listLCM xs / (unitSum xs).den

theorem quad_pos (a g h k : Nat) (ha : 0<a) : ∀ d ∈ quad a g h k, 0<d := by
  intro d hd
  simp [quad] at hd
  rcases hd with rfl | rfl | rfl | rfl <;> omega

theorem quad_nodup (a g h k : Nat) (hg : 0<g) (hh : 0<h) (hk : 0<k) :
    (quad a g h k).Nodup := by simp [quad];omega

theorem quad_span (a g h k : Nat) (hg : g≤2) (hh : h≤2) (hk : k≤2) :
    ∀ d ∈ quad a g h k, a≤d ∧ d≤a+6 := by
  intro d hd
  simp [quad] at hd
  rcases hd with rfl | rfl | rfl | rfl <;> omega

theorem quad_shift (a g h k s : Nat) :
    (quad a g h k).map (·+s) = quad (a+s) g h k := by
  simp [quad]
  omega

theorem quad_two_table :
    ∀ (a : Fin 17) (g h k : Fin 3), 0<a.val → 0<g.val → g.val≤2 →
      0<h.val → h.val≤2 → 0<k.val → k.val≤2 →
      (loss (quad a.val g.val h.val k.val)).factorization 2 ≤ 1 := by
  decide +kernel

theorem quad_three_table :
    ∀ (a : Fin 10) (g h k : Fin 3), 0<a.val → 0<g.val → g.val≤2 →
      0<h.val → h.val≤2 → 0<k.val → k.val≤2 →
      (loss (quad a.val g.val h.val k.val)).factorization 3 ≤ 1 := by
  decide +kernel

theorem quad_small_valuation (a g h k : Nat)
    (ha : 0<a) (hg : 0<g ∧ g≤2) (hh : 0<h ∧ h≤2) (hk : 0<k ∧ k≤2) :
    (loss (quad a g h k)).factorization 2 ≤ 1 ∧
    (loss (quad a g h k)).factorization 3 ≤ 1 := by
  constructor
  · let r := (a-1)%16+1
    have hr : 0<r ∧ r≤16 := by dsimp [r]; omega
    have hre : a = r+16*((a-1)/16) := by dsimp [r]; omega
    have hs : 2^(2*2) ∣ 16*((a-1)/16) := by norm_num
    have hp := translate_loss_sharp_local (quad r g h k) (16*((a-1)/16)) 2 2 r 6
      Nat.prime_two (quad_pos _ _ _ _ hr.1) (quad_nodup _ _ _ _ hg.1 hh.1 hk.1)
      (quad_span _ _ _ _ hg.2 hh.2 hk.2) (by decide) (by decide) hs
    rw [quad_shift,← hre] at hp
    change (loss (quad r g h k)).factorization 2 = (loss (quad a g h k)).factorization 2 at hp
    rw [← hp]
    exact quad_two_table ⟨r,by omega⟩ ⟨g,by omega⟩ ⟨h,by omega⟩ ⟨k,by omega⟩
      hr.1 hg.1 hg.2 hh.1 hh.2 hk.1 hk.2
  · let r := (a-1)%9+1
    have hr : 0<r ∧ r≤9 := by dsimp [r]; omega
    have hre : a = r+9*((a-1)/9) := by dsimp [r]; omega
    have hs : 3^(2*1) ∣ 9*((a-1)/9) := by norm_num
    have hp := translate_loss_sharp_local (quad r g h k) (9*((a-1)/9)) 3 1 r 6
      Nat.prime_three (quad_pos _ _ _ _ hr.1) (quad_nodup _ _ _ _ hg.1 hh.1 hk.1)
      (quad_span _ _ _ _ hg.2 hh.2 hk.2) (by decide) (by decide) hs
    rw [quad_shift,← hre] at hp
    change (loss (quad r g h k)).factorization 3 = (loss (quad a g h k)).factorization 3 at hp
    rw [← hp]
    exact quad_three_table ⟨r,by omega⟩ ⟨g,by omega⟩ ⟨h,by omega⟩ ⟨k,by omega⟩
      hr.1 hg.1 hg.2 hh.1 hh.2 hk.1 hk.2

theorem quad_loss_budget (a g h k : Nat)
    (ha : 0<a) (hg : 0<g ∧ g≤2) (hh : 0<h ∧ h≤2) (hk : 0<k ∧ k≤2) :
    loss (quad a g h k) ∣ 30 := by
  let xs := quad a g h k
  have hpos := quad_pos a g h k ha
  have hL := listLCM_pos xs hpos
  have hr := reduced_den_divides_common_multiple xs _ hL hpos (fun d hd => dvd_listLCM xs d hd)
  have hQ : 0 < loss xs := Nat.div_pos (Nat.le_of_dvd hL hr) (unitSum xs).den_pos
  have hloss := block_cancellation_loss xs a 6 hpos
    (quad_nodup _ _ _ _ hg.1 hh.1 hk.1) (quad_span _ _ _ _ hg.2 hh.2 hk.2)
  change loss xs ∣ 60 at hloss
  have hval := quad_small_valuation a g h k ha hg hh hk
  apply (Nat.factorization_prime_le_iff_dvd hQ.ne' (by decide : (30:Nat)≠0)).1
  intro p hp
  by_cases h₂ : p=2
  · subst p
    rw [show (30:Nat).factorization 2=1 by decide +kernel]
    exact hval.1
  · have hle := (Nat.factorization_prime_le_iff_dvd hQ.ne' (by decide : (60:Nat)≠0)).2 hloss p hp
    have hfact : (60:Nat).factorization p = (30:Nat).factorization p := by
      rw [show (60:Nat)=2*30 by decide, Nat.factorization_mul (by decide) (by decide)]
      have hz : (2:Nat).factorization p=0 := by
        rw [Nat.Prime.factorization Nat.prime_two]
        simp [h₂]
      simp [hz]
    omega

theorem quad_group_loss (blocks : List (List Nat))
    (h : ∀ b ∈ blocks, ∃ a g j k : Nat, 0 < a ∧
        (0 < g ∧ g ≤ 2) ∧ (0 < j ∧ j ≤ 2) ∧ (0 < k ∧ k ≤ 2) ∧ b = quad a g j k) :
    listLCM blocks.flatten ∣ 30 * listLCM (blocks.map (fun b => (unitSum b).den)) := by
  apply group_loss_uniform
  · intro b hb d hd
    obtain ⟨a,g,j,k,ha,hg,hj,hk,rfl⟩ := h b hb
    exact quad_pos a g j k ha d hd
  · intro b hb
    obtain ⟨a,g,j,k,ha,hg,hj,hk,rfl⟩ := h b hb
    exact quad_loss_budget a g j k ha hg hj hk

#print axioms quad_group_loss
#print axioms quad_loss_budget
#print axioms quad_small_valuation
#print axioms quad_two_table
#print axioms quad_three_table
end Erdos287
