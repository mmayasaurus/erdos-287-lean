import TerminalDyadicGrid
import PrimeIntervalPool
open Classical
open scoped BigOperators
namespace Erdos287

/-- A full dyadic prime band at a smaller scale than the initial
high-pole cutoff forces many additional omissions of each parity.
The scale parameter L may grow, subject to the explicit pole budget. -/
theorem terminal_parity_band (S:Finset ℕ) (a H L K:ℕ)
    (hL:0<L) (hK:0<K) (ha:a≤3*L*H)
    (hH:16*L≤H/2) (hgridK:K≤H/2)
    (hbudget:poleBudget (16*L)≤H/2)
    (hS:∀ n∈S,0<n∧n≤8*L*H) (hg:(gridMass S).den∣K)
    (b:ℕ) (hb:b<2):
    (halfPrimePool H).card*L≤
      ((Finset.Icc a (8*L*H)).filter (fun n=>n∉S∧¬highPoleSite (2*H) n∧n%2=b)).card := by
  classical
  let J:Finset ℕ:=(Finset.range L).image (fun i=>6*L+2*i+b)
  let P:=halfPrimePool H
  have hp:∀ p∈P,p.Prime∧H/2<p∧p≤H:=by
    intro p hp
    have hh:=Finset.mem_sdiff.mp hp
    exact ⟨(Nat.mem_primesLE.mp hh.1).2,by
      by_contra! h
      exact hh.2 (Nat.mem_primesLE.mpr ⟨h,(Nat.mem_primesLE.mp hh.1).2⟩),
      (Nat.mem_primesLE.mp hh.1).1⟩
  have hp':∀ p∈P,p.Prime∧p≤2*H∧K<p∧(8*L*H)/p≤16*L∧poleBudget (16*L)<p:=by
    intro p h
    obtain ⟨hprime,hlo,hhi⟩:=hp p h
    have hd:8*L*H<(16*L+1)*p:=by
      have he:H<2*p:=by omega
      nlinarith
    exact ⟨hprime,by omega,by omega,by
      have hh:8*L*H/p<16*L+1:=(Nat.div_lt_iff_lt_mul hprime.pos).mpr hd
      omega,by omega⟩
  have hj:∀ j∈J,0<j∧∀ p∈P,j<p∧a≤p*j∧p*j≤8*L*H∧p%2=1:=by
    intro j hj
    obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hj
    have hi':i<L:=Finset.mem_range.mp hi
    have hjlo:6*L≤6*L+2*i+b:=by omega
    have hjhi:6*L+2*i+b≤8*L:=by omega
    refine ⟨by omega,?_⟩
    intro p h
    obtain ⟨hprime,hlo,hhi⟩:=hp p h
    have hpar:=hprime.eq_two_or_odd
    have hp2:p≠2:=by omega
    have hpodd:p%2=1:=by
      rcases hpar with h|h
      · contradiction
      · omega
    have h2:H<2*p:=by omega
    exact ⟨by omega,by nlinarith,by nlinarith,hpodd⟩
  have hJpar:∀ j∈J,j%2=b:=by
    intro j hj
    obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hj
    omega
  have hJcard:J.card=L:=by
    dsimp [J]
    rw [Finset.card_image_of_injective _ (show Function.Injective (fun i:ℕ=>6*L+2*i+b) from fun i j h=>by simp only at h; omega),Finset.card_range]
  have hfilter:J.filter (fun j=>j%2=b)=J:=Finset.filter_true_of_mem hJpar
  have h:=terminal_mixed_parity_count S P J a (8*L*H) (2*H) K (16*L) hp' hj hS hg hK b
  rw [hfilter,hJcard] at h
  exact h
#print axioms terminal_parity_band
end Erdos287
