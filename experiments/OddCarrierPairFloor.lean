import MixedTriplePhaseOrder
open scoped BigOperators
namespace Erdos287

def selectedWeight (S:Finset ℕ) (w:ℕ→ℚ) (n:ℕ):ℚ := if n∈S then w n else 0

/-- The mass on the 2k sites strictly between carriers d and d+2k+1. -/
def oddCarrierInterior (S:Finset ℕ) (w:ℕ→ℚ) (d k:ℕ):ℚ :=
    ∑ j∈Finset.range (2*k),selectedWeight S w (d+j+1)

private theorem selected_pair_lower (S:Finset ℕ) (w:ℕ→ℚ) (n:ℕ)
    (hw:∀ n,0≤w n) (hm:∀ n,w (n+1)≤w n)
    (h:n∈S∨n+1∈S):w (n+1)≤selectedWeight S w n+selectedWeight S w (n+1) := by
  unfold selectedWeight
  rcases h with h|h
  · rw [if_pos h];split_ifs <;> linarith [hw n,hm n]
  · rw [if_pos h];split_ifs <;> linarith [hw n]

private theorem sum_even_odd (f:ℕ→ℚ) (k:ℕ):
    (∑ j∈Finset.range (2*k),f j)=∑ i∈Finset.range k,(f (2*i)+f (2*i+1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2*(k+1)=2*k+1+1 by omega,Finset.sum_range_succ,Finset.sum_range_succ,ih,Finset.sum_range_succ]
    ring

/-- If both odd-separated carriers are omitted, intervening sites must
pay a strict extra terminal weight beyond the left-omitted floor.
No assumption on prime arithmetic is needed. -/
theorem odd_carrier_both_omitted (S:Finset ℕ) (w:ℕ→ℚ) (a M d k:ℕ)
    (hg:gapSafe S a M) (hd:a≤d) (hM:d+2*k+1≤M) (hk:0<k)
    (hL:d∉S) (hR:d+2*k+1∉S)
    (hw:∀ n,0≤w n) (hm:∀ n,w (n+1)≤w n):
    (∑ i∈Finset.range k,w (d+2*i+1))+w (d+2*k) ≤ oddCarrierInterior S w d k := by
  have hfirst:d+1∈S := (hg.2.2 d hd (by omega)).resolve_left hL
  have hlast:d+2*k∈S := (hg.2.2 (d+2*k) (by omega) (by omega)).resolve_right hR
  have hpair : ∀ i∈Finset.range (k-1), w (d+2*i+3) ≤
      selectedWeight S w (d+2*i+2)+selectedWeight S w (d+2*i+3) := by
    intro i hi
    have hi':i<k-1:=Finset.mem_range.mp hi
    have h:= selected_pair_lower S w (d+2*i+2) hw hm
      (hg.2.2 (d+2*i+2) (by omega) (by omega))
    simpa [show d+2*i+2+1=d+2*i+3 by omega] using h
  have hs:=Finset.sum_le_sum hpair
  have hk':k-1+1=k:=by omega
  have hl:(∑ i∈Finset.range k,w (d+2*i+1)) =
      w (d+1)+∑ i∈Finset.range (k-1),w (d+2*i+3) := by
    calc
      _ = (∑ i∈Finset.range (k-1),w (d+2*(i+1)+1))+w (d+2*0+1) := by
        conv_lhs => rw [←hk',Finset.sum_range_succ']
      _ = _ := by
        rw [add_comm]
        congr 1
  have hr:oddCarrierInterior S w d k =
      w (d+1)+(∑ i∈Finset.range (k-1),
        (selectedWeight S w (d+2*i+2)+selectedWeight S w (d+2*i+3)))+w (d+2*k):=by
    unfold oddCarrierInterior
    rw [show 2*k=2*(k-1)+1+1 by omega,Finset.sum_range_succ,Finset.sum_range_succ']
    rw [sum_even_odd]
    simp only [Nat.add_zero,selectedWeight,if_pos hfirst]
    have hidx: d+(2*(k-1)+1)+1=d+2*k:=by omega
    rw [hidx,if_pos hlast]
    rw [show d+(2*(k-1)+1+1)=d+2*k by omega]
    congr 1
    rw [add_comm]
    congr 1
  rw [hl,hr]
  linarith

#print axioms odd_carrier_both_omitted
end Erdos287
