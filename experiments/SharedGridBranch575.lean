import SharedGridBranchTransfer
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 1000000

def branch575Allowed:Finset ℕ:=(Finset.Icc 286 575).filter (fun n=>41∣n ∨ ¬7∣n)
def branch575Row:Finset ℕ:={287,328,369,410,451,492,533,574}
def branch575Menus:Finset (Finset ℕ):=branch575Row.powerset.filter
  (fun R=>41∣∑ n∈R,360360/(n/41))
def branch575D:ℕ:=503903861750857604208503929550115047777551511259965450827820429076356005780204742486720297140631556087211725583542970795151815655394085743584922073893140355307288981982234604454340274507611025884903701220625835595167716948324528515925601728000

theorem branch575_old_menu_count : branch575Menus.card=6:=by decide +kernel

/-- The full permitted complement is nonempty and can coexist
with some nonempty ordinary prime-row choices and gap geometry. -/
def branch575Witness:Finset ℕ:=(branch575Allowed.filter (fun n=>¬41∣n))∪{328,492,533,574}
theorem branch575_old_gap_witness :
    branch575Witness⊆branch575Allowed ∧ gapSafe branch575Witness 286 575 ∧
    (branch575Witness.filter (fun n=>41∣n)).Nonempty ∧
    41∣∑ n∈branch575Witness.filter (fun n=>41∣n),360360/(n/41):=by
  refine ⟨by decide +kernel,⟨by decide +kernel,by decide +kernel,?_⟩,by decide +kernel,by decide +kernel⟩
  have h:∀ i∈Finset.Ico 286 575,i∈branch575Witness ∨ i+1∈branch575Witness:=by decide +kernel
  intro i hi hj
  exact h i (Finset.mem_Ico.mpr ⟨hi,hj⟩)

theorem branch575_row_empty (S:Finset ℕ)
    (hS:S⊆branch575Allowed) (hs:∑ n∈S,(1:ℚ)/n=1) :
    S.filter (fun n=>41∣n)=∅ := by
  have hI:∀ n∈branch575Allowed,0<n ∧ (if 41∣n then n/41∣360360 else n∣branch575D):=by decide +kernel
  have h:=actual_selection_shared_grid S branch575Allowed 41 360360 branch575D hS (by decide) (by decide) (by decide) (by decide) (by decide) hI hs
  have hmod:41*(360360/Nat.gcd 360360 branch575D)=287:=by decide +kernel
  rw [hmod] at h
  let R:=S.filter (fun n=>41∣n)
  have hR:R⊆branch575Row:=by
    intro n hn
    have hh:∀ n∈branch575Allowed.filter (fun n=>41∣n),n∈branch575Row:=by decide +kernel
    exact hh n (Finset.mem_filter.mpr ⟨hS (Finset.mem_filter.mp hn).1,(Finset.mem_filter.mp hn).2⟩)
  have hh:∀ R∈branch575Row.powerset,287∣∑ n∈R,360360/(n/41)→R=∅:=by decide +kernel
  exact hh R (Finset.mem_powerset.mpr hR) h
#print axioms branch575_old_gap_witness
#print axioms branch575_row_empty
end Erdos287
