import BoundedDigitRefine
open scoped BigOperators
namespace Erdos287

/-- Coprime scale factors combine consecutive attainable intervals
into a finer grid. If the first interval covers u residue digits,
only its first u values are needed to refine the second interval. -/
theorem twin_scale_interval (C R:Finset ℕ) (w:ℕ→ℕ) (u v A B:ℕ)
    (hu:0<u) (hv:0<v) (hc:u.Coprime v) (hd:Disjoint C R)
    (hC:∀ i∈C,v∣w i) (hR:∀ i∈R,u∣w i)
    (hA:attainsInterval C (fun i=>w i/v) 0 A)
    (hB:attainsInterval R (fun i=>w i/u) 0 B)
    (hwidth:u-1≤A) :
    attainsInterval (C∪R) w (v*(u-1)) (u*B) := by
  classical
  rw [Finset.union_comm]
  have h := bounded_digit_refine R C w 0 B u (v*(u-1)) hu hd.symm hR hB
  simp only [mul_zero,zero_add] at h
  apply h
  intro r hr
  haveI : NeZero u:=⟨hu.ne'⟩
  have hunit : IsUnit (v:ZMod u):=ZMod.isUnit_iff_coprime v u |>.mpr hc.symm
  obtain ⟨x,hx⟩ := hunit.exists_right_inv
  let j:=((r:ZMod u)*x).val
  have hj:j<u:=ZMod.val_lt _
  have hjA:j≤A:=by omega
  obtain ⟨T,hT,ht⟩:=hA j (by omega) hjA
  have hsum:∑ i∈T,w i=v*j := by
    rw [←ht,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    exact (Nat.mul_div_cancel' (hC i (hT hi))).symm
  refine ⟨T,hT,?_,?_⟩
  · rw [hsum]
    have he:((v*j:ℕ):ZMod u)=(r:ZMod u) := by
      rw [Nat.cast_mul]
      have hh:(j:ZMod u)=(r:ZMod u)*x:=ZMod.natCast_zmod_val _
      rw [hh]
      calc
        _ = (r:ZMod u)*((v:ZMod u)*x) := by ring
        _ = _ := by rw [hx,mul_one]
    have hm := (ZMod.natCast_eq_natCast_iff _ _ _).mp he
    simpa [Nat.ModEq,Nat.mod_eq_of_lt hr] using hm
  · rw [hsum]
    exact Nat.mul_le_mul_left _ (by omega)
#print axioms twin_scale_interval
end Erdos287
