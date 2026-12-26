import ResidueProgressionCount
open scoped BigOperators
namespace Erdos287

theorem coprime_progression_residue (D p u:ℕ) (hD:0<D) (hp:0<p) (hcop:p.Coprime D) :
    ∃ s<D,∀ i:ℕ,D∣u+p*i ↔ i%D=s := by
  obtain ⟨z,hzp,hzD⟩:=Nat.chineseRemainder hcop u 0
  let Z:=z+p*D*u
  have hzmod:Z≡z [MOD p]:=by
    change (z+p*D*u)%p=z%p
    rw [show p*D*u=(D*u)*p by ring,Nat.add_mul_mod_self_right]
  have hzmodD:Z≡z [MOD D]:=by
    change (z+p*D*u)%D=z%D
    rw [show p*D*u=(p*u)*D by ring,Nat.add_mul_mod_self_right]
  have huZ:u≤Z:=by
    have hh:1≤p*D:=Nat.mul_pos hp hD
    have hh':u≤p*D*u:=by simpa using Nat.mul_le_mul_right u hh
    dsimp [Z];omega
  have hdiff:p∣Z-u:=by
    have hh:=hzmod.trans hzp
    have hh':Z-u≡u-u [MOD p]:=hh.sub_right huZ le_rfl
    simpa [Nat.ModEq,Nat.dvd_iff_mod_eq_zero] using hh'
  obtain ⟨j,hj⟩:=hdiff
  have hZ:Z=u+p*j:=by omega
  have hj0:D∣u+p*j:=by
    rw [←hZ]
    have hh:=hzmodD.trans hzD
    simpa [Nat.ModEq,Nat.dvd_iff_mod_eq_zero] using hh
  refine ⟨j%D,Nat.mod_lt _ hD,?_⟩
  intro i
  constructor
  · intro hi
    have he:u+p*i≡u+p*j [MOD D]:=by
      change (u+p*i)%D=(u+p*j)%D
      rw [Nat.mod_eq_zero_of_dvd hi,Nat.mod_eq_zero_of_dvd hj0]
    exact Nat.ModEq.cancel_left_of_coprime hcop.symm (Nat.ModEq.add_left_cancel Nat.ModEq.rfl he)
  · intro hi
    have he:i≡j [MOD D]:=hi
    have hh: u+p*i≡u+p*j [MOD D]:=Nat.ModEq.rfl.add (he.mul_left p)
    change (u+p*i)%D=(u+p*j)%D at hh
    rw [Nat.mod_eq_zero_of_dvd hj0] at hh
    exact Nat.dvd_of_mod_eq_zero hh

theorem coprime_progression_error (X D p u:ℕ) (hD:0<D) (hp:0<p) (hcop:p.Coprime D) :
    |(((Finset.range X).filter (fun i=>D∣u+p*i)).card:ℚ)-(X:ℚ)/D|<1 := by
  obtain ⟨s,hs,hh⟩:=coprime_progression_residue D p u hD hp hcop
  have he:(Finset.range X).filter (fun i=>D∣u+p*i)=(Finset.range X).filter (fun i=>i%D=s):=by
    ext i
    simp only [Finset.mem_filter]
    rw [hh i]
  rw [he]
  exact residue_progression_error X D s hD hs
#print axioms coprime_progression_residue
#print axioms coprime_progression_error
end Erdos287
