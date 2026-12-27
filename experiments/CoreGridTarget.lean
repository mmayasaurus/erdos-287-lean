import ContactMassDebt
open scoped BigOperators
namespace Erdos287

/-- If the complement's exact mass can be forced onto a tiny shared
grid segment, the global row subtotal is uniquely pinned down. -/
theorem core_mass_pinning {ι:Type*} [DecidableEq ι] (J:Finset ι) (x:ι→ℚ) (C:ι→ℕ)
    (y z L U:ℚ) (B:ℕ)
    (hs:(∑ i∈J,x i)+y=1) (hx:∀ i∈J,(x i).den∣C i)
    (hy:y.den∣B) (hz:z.den∣Nat.gcd (J.lcm C) B)
    (hD:0<J.lcm C) (hB:0<B)
    (hyl:L≤y) (hyu:y≤U) (hzl:L≤z) (hzu:z≤U)
    (hsmall:U-L<1/(Nat.gcd (J.lcm C) B:ℕ)) :
    y=z ∧ (∑ i∈J,x i)=1-z := by
  have hden:(∑ i∈J,x i).den∣J.lcm C:=sum_den_dvd_common _ _ _ (fun i hi=>(hx i hi).trans (Finset.dvd_lcm hi))
  have hygrid:y.den∣Nat.gcd (J.lcm C) B:=by
    have hh:=row_shared_grid y (∑ i∈J,x i) 1 B (J.lcm C) 1 (by linarith) hy hden (by decide)
    simpa [Nat.gcd_comm] using hh
  have h:=core_grid_unique y z (J.lcm C) B L U hD hB hygrid hz hyl hyu hzl hzu hsmall
  exact ⟨h,by linarith⟩

#print axioms core_mass_pinning
end Erdos287
