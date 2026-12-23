module
public import QuadrupleCancellation
@[expose] public section
namespace Erdos287

def fiveBlock (a g h j k : Nat) : List Nat := [a,a+g,a+g+h,a+g+h+j,a+g+h+j+k]
theorem five_pos (a g h j k : Nat) (ha : 0<a) : ∀ d ∈ fiveBlock a g h j k, 0<d := by
  intro d hd
  simp [fiveBlock] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl <;> omega
theorem five_nodup (a g h j k : Nat) (hg : 0<g) (hh : 0<h) (hj : 0<j) (hk : 0<k) :
    (fiveBlock a g h j k).Nodup := by simp [fiveBlock];omega
theorem five_span (a g h j k : Nat) (hg : g≤2) (hh : h≤2) (hj : j≤2) (hk : k≤2) :
    ∀ d ∈ fiveBlock a g h j k, a≤d ∧ d≤a+8 := by
  intro d hd
  simp [fiveBlock] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl <;> omega
theorem five_shift (a g h j k s : Nat) :
    (fiveBlock a g h j k).map (·+s) = fiveBlock (a+s) g h j k := by
  simp [fiveBlock]
  omega
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem five_two_table :
    ∀ (a : Fin 65) (g h j k : Fin 3), 0<a.val → 0<g.val → g.val≤2 → 0<h.val → h.val≤2 → 0<j.val → j.val≤2 → 0<k.val → k.val≤2 →
      (loss (fiveBlock a.val g.val h.val j.val k.val)).factorization 2 ≤ 1 := by
  decide +kernel
theorem five_two_valuation (a g h j k : Nat)
    (ha : 0<a) (hg : 0<g ∧ g≤2) (hh : 0<h ∧ h≤2) (hj : 0<j ∧ j≤2) (hk : 0<k ∧ k≤2) :
    (loss (fiveBlock a g h j k)).factorization 2 ≤ 1 := by
  let r := (a-1)%64+1
  have hr : 0<r ∧ r≤64 := by dsimp [r]; omega
  have hre : a = r+64*((a-1)/64) := by dsimp [r]; omega
  have hs : 2^(2*3) ∣ 64*((a-1)/64) := by norm_num
  have hp := translate_loss_sharp_local (fiveBlock r g h j k) (64*((a-1)/64)) 2 3 r 8
    Nat.prime_two (five_pos r g h j k hr.1) (five_nodup r g h j k hg.1 hh.1 hj.1 hk.1)
    (five_span r g h j k hg.2 hh.2 hj.2 hk.2) (by decide) (by decide) hs
  rw [five_shift,← hre] at hp
  change (loss (fiveBlock r g h j k)).factorization 2 = (loss (fiveBlock a g h j k)).factorization 2 at hp
  rw [← hp]
  exact five_two_table ⟨r,by omega⟩ ⟨g,by omega⟩ ⟨h,by omega⟩ ⟨j,by omega⟩ ⟨k,by omega⟩ hr.1 hg.1 hg.2 hh.1 hh.2 hj.1 hj.2 hk.1 hk.2

theorem five_loss_budget (a g h j k : Nat)
    (ha : 0<a) (hg : 0<g ∧ g≤2) (hh : 0<h ∧ h≤2) (hj : 0<j ∧ j≤2) (hk : 0<k ∧ k≤2) :
    loss (fiveBlock a g h j k) ∣ 210 := by
  let xs := fiveBlock a g h j k
  have hpos := five_pos a g h j k ha
  have hL := listLCM_pos xs hpos
  have hr := reduced_den_divides_common_multiple xs _ hL hpos (fun d hd => dvd_listLCM xs d hd)
  have hQ : 0 < loss xs := Nat.div_pos (Nat.le_of_dvd hL hr) (unitSum xs).den_pos
  have hloss := block_cancellation_loss xs a 8 hpos
    (five_nodup a g h j k hg.1 hh.1 hj.1 hk.1) (five_span a g h j k hg.2 hh.2 hj.2 hk.2)
  change loss xs ∣ 840 at hloss
  have hval := five_two_valuation a g h j k ha hg hh hj hk
  apply (Nat.factorization_prime_le_iff_dvd hQ.ne' (by decide : (210:Nat)≠0)).1
  intro p hp
  by_cases h₂ : p=2
  · subst p
    rw [show (210:Nat).factorization 2=1 by decide +kernel]
    exact hval
  · have hle := (Nat.factorization_prime_le_iff_dvd hQ.ne' (by decide : (840:Nat)≠0)).2 hloss p hp
    have hfact : (840:Nat).factorization p = (210:Nat).factorization p := by
      rw [show (840:Nat)=(4)*210 by decide, Nat.factorization_mul (by decide) (by decide)]
      have hz : (4:Nat).factorization p=0 := by
        rw [show (4:Nat)=2*2 by decide, Nat.factorization_mul (by decide) (by decide)]
        simp [Nat.Prime.factorization Nat.prime_two,h₂]
      simp [hz]
    omega

#print axioms five_loss_budget
#print axioms five_two_valuation
#print axioms five_two_table
end Erdos287
