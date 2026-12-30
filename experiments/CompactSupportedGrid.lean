import CompactBoundedCarry
import CompactPrimePole
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- A local inverse replaces a prime-free cofactor division on any
global grid. -/
theorem inverse_cofactor_weight (m L c i:ℕ)
    (hc:c∣L) (hcop:m.Coprime c) (hi:c*i ≡ 1 [MOD m]):
    L/c ≡ L*i [MOD m] := by
  apply Nat.ModEq.cancel_left_of_coprime hcop
  rw [Nat.mul_comm c (L/c),Nat.div_mul_cancel hc]
  have h:=hi.mul_left L
  simpa [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using h.symm

/-- A target-prime grid does not need the other prime factors of the
denominator LCM in its modular computation. -/
theorem supported_weight (m L d g c i:ℕ)
    (hd:d=g*c) (hg:g∣m) (hc:c∣L) (hd0:0<d)
    (hcop:m.Coprime c) (hi:c*i ≡ 1 [MOD m]):
    (m*L)/d ≡ L*((m/g)*i) [MOD m] := by
  have he: (m*L)/d=(m/g)*(L/c):=by
    have hdiv:d∣m*L:=by rw [hd];exact mul_dvd_mul hg hc
    apply Nat.eq_of_mul_eq_mul_right hd0
    rw [Nat.div_mul_cancel hdiv,hd]
    calc
      m*L=(m/g*g)*(L/c*c):=by rw [Nat.div_mul_cancel hg,Nat.div_mul_cancel hc]
      _=_:=by ring
  rw [he]
  simpa [Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm] using
    (inverse_cofactor_weight m L c i hc hcop hi).mul_left (m/g)

theorem supported_grid_sum (S:Finset ℕ) (m L:ℕ) (w:ℕ→ℕ)
    (h:∀ d∈S, (m*L)/d ≡ L*w d [MOD m]) :
    (∑ d∈S,(m*L)/d) ≡ L*(∑ d∈S,w d) [MOD m] := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [Nat.ModEq]
  | @insert d S hd ih =>
    rw [Finset.sum_insert hd,Finset.sum_insert hd,Nat.mul_add]
    exact (h d (Finset.mem_insert_self _ _)).add
      (ih (fun d hh=>h d (Finset.mem_insert_of_mem hh)))

theorem supported_grid_dvd_iff (S:Finset ℕ) (m L:ℕ) (w:ℕ→ℕ)
    (hcop:m.Coprime L)
    (h:∀ d∈S, (m*L)/d ≡ L*w d [MOD m]) :
    m∣(∑ d∈S,(m*L)/d) ↔ m∣(∑ d∈S,w d) := by
  have he:=supported_grid_sum S m L w h
  rw [he.dvd_iff (dvd_refl m)]
  exact ⟨hcop.dvd_of_dvd_mul_left,fun h=>dvd_mul_of_dvd_right h L⟩

#print axioms inverse_cofactor_weight
#print axioms supported_weight
#print axioms supported_grid_dvd_iff
end Erdos287
