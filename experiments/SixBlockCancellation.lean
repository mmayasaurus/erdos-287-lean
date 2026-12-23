module
public import QuadrupleCancellation
@[expose] public section
namespace Erdos287

def sixBlock (a g h j k l : Nat) : List Nat := [a,a+g,a+g+h,a+g+h+j,a+g+h+j+k,a+g+h+j+k+l]
theorem six_pos (a g h j k l : Nat) (ha : 0<a) : ∀ d ∈ sixBlock a g h j k l, 0<d := by
  intro d hd
  simp [sixBlock] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
theorem six_nodup (a g h j k l : Nat) (hg : 0<g) (hh : 0<h) (hj : 0<j) (hk : 0<k) (hl : 0<l) :
    (sixBlock a g h j k l).Nodup := by simp [sixBlock];omega
theorem six_span (a g h j k l : Nat) (hg : g≤2) (hh : h≤2) (hj : j≤2) (hk : k≤2) (hl : l≤2) :
    ∀ d ∈ sixBlock a g h j k l, a≤d ∧ d≤a+10 := by
  intro d hd
  simp [sixBlock] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
theorem six_shift (a g h j k l s : Nat) :
    (sixBlock a g h j k l).map (·+s) = sixBlock (a+s) g h j k l := by
  simp [sixBlock]
  omega
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem six_two_table :
    ∀ (a : Fin 65) (g h j k l : Fin 3), 0<a.val → 0<g.val → g.val≤2 → 0<h.val → h.val≤2 → 0<j.val → j.val≤2 → 0<k.val → k.val≤2 → 0<l.val → l.val≤2 →
      (loss (sixBlock a.val g.val h.val j.val k.val l.val)).factorization 2 ≤ 2 := by
  decide +kernel
theorem six_two_valuation (a g h j k l : Nat)
    (ha : 0<a) (hg : 0<g ∧ g≤2) (hh : 0<h ∧ h≤2) (hj : 0<j ∧ j≤2) (hk : 0<k ∧ k≤2) (hl : 0<l ∧ l≤2) :
    (loss (sixBlock a g h j k l)).factorization 2 ≤ 2 := by
  let r := (a-1)%64+1
  have hr : 0<r ∧ r≤64 := by dsimp [r]; omega
  have hre : a = r+64*((a-1)/64) := by dsimp [r]; omega
  have hs : 2^(2*3) ∣ 64*((a-1)/64) := by norm_num
  have hp := translate_loss_sharp_local (sixBlock r g h j k l) (64*((a-1)/64)) 2 3 r 10
    Nat.prime_two (six_pos r g h j k l hr.1) (six_nodup r g h j k l hg.1 hh.1 hj.1 hk.1 hl.1)
    (six_span r g h j k l hg.2 hh.2 hj.2 hk.2 hl.2) (by decide) (by decide) hs
  rw [six_shift,← hre] at hp
  change (loss (sixBlock r g h j k l)).factorization 2 = (loss (sixBlock a g h j k l)).factorization 2 at hp
  rw [← hp]
  exact six_two_table ⟨r,by omega⟩ ⟨g,by omega⟩ ⟨h,by omega⟩ ⟨j,by omega⟩ ⟨k,by omega⟩ ⟨l,by omega⟩ hr.1 hg.1 hg.2 hh.1 hh.2 hj.1 hj.2 hk.1 hk.2 hl.1 hl.2

theorem six_loss_budget (a g h j k l : Nat)
    (ha : 0<a) (hg : 0<g ∧ g≤2) (hh : 0<h ∧ h≤2) (hj : 0<j ∧ j≤2) (hk : 0<k ∧ k≤2) (hl : 0<l ∧ l≤2) :
    loss (sixBlock a g h j k l) ∣ 1260 := by
  let xs := sixBlock a g h j k l
  have hpos := six_pos a g h j k l ha
  have hL := listLCM_pos xs hpos
  have hr := reduced_den_divides_common_multiple xs _ hL hpos (fun d hd => dvd_listLCM xs d hd)
  have hQ : 0 < loss xs := Nat.div_pos (Nat.le_of_dvd hL hr) (unitSum xs).den_pos
  have hloss := block_cancellation_loss xs a 10 hpos
    (six_nodup a g h j k l hg.1 hh.1 hj.1 hk.1 hl.1) (six_span a g h j k l hg.2 hh.2 hj.2 hk.2 hl.2)
  change loss xs ∣ 2520 at hloss
  have hval := six_two_valuation a g h j k l ha hg hh hj hk hl
  apply (Nat.factorization_prime_le_iff_dvd hQ.ne' (by decide : (1260:Nat)≠0)).1
  intro p hp
  by_cases h₂ : p=2
  · subst p
    rw [show (1260:Nat).factorization 2=2 by decide +kernel]
    exact hval
  · have hle := (Nat.factorization_prime_le_iff_dvd hQ.ne' (by decide : (2520:Nat)≠0)).2 hloss p hp
    have hfact : (2520:Nat).factorization p = (1260:Nat).factorization p := by
      rw [show (2520:Nat)=(2)*1260 by decide, Nat.factorization_mul (by decide) (by decide)]
      have hz : (2:Nat).factorization p=0 := by
        
        simp [Nat.Prime.factorization Nat.prime_two,h₂]
      simp [hz]
    omega

#print axioms six_loss_budget
#print axioms six_two_valuation
#print axioms six_two_table
end Erdos287
