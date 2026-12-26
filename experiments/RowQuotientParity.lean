import ActualFullDyadicRepair
open scoped BigOperators
namespace Erdos287

/-- For any positive grid D and positive selected divisors, the
parity of the cleared sum is exactly the count of its maximal
dyadic-valuation carriers, modulo two. -/
theorem cleared_grid_parity (D:ℕ) (S:Finset ℕ) (hD:0<D)
    (hS:∀ n∈S,0<n ∧ n∣D) :
    (∑ n∈S,D/n)%2=(S.filter (fun n=>n.factorization 2=D.factorization 2)).card%2 := by
  classical
  have hval(n:ℕ)(hn:n∈S):(D/n).factorization 2+n.factorization 2=D.factorization 2:=by
    obtain ⟨h0,hd⟩:=hS n hn
    have hw:0<D/n:=Nat.div_pos (Nat.le_of_dvd hD hd) h0
    have h:=congrArg (fun k:ℕ=>k.factorization 2) (Nat.div_mul_cancel hd)
    rwa [Nat.factorization_mul hw.ne' h0.ne',Finsupp.add_apply] at h
  have he(n:ℕ)(hn:n∈S):D/n%2=(if n.factorization 2=D.factorization 2 then 1 else 0):=by
    have hv:=hval n hn
    have h0:0<D/n:=Nat.div_pos (Nat.le_of_dvd hD (hS n hn).2) (hS n hn).1
    have hh:=Nat.prime_two.dvd_iff_one_le_factorization h0.ne'
    split
    · rename_i h
      have hnd:¬2∣D/n:=fun h'=>by have :=hh.mp h';omega
      have hmod:=Nat.mod_lt (D/n) (by decide : 0<2)
      have hne:=fun h':D/n%2=0=>hnd (Nat.dvd_iff_mod_eq_zero.mpr h')
      omega
    · rename_i h
      exact Nat.dvd_iff_mod_eq_zero.mp (hh.mpr (by omega))
  have hmod: (∑ n∈S,D/n) ≡ (∑ n∈S,if n.factorization 2=D.factorization 2 then 1 else 0) [MOD 2]:=
    Nat.ModEq.sum (fun n hn=>by dsimp [Nat.ModEq];rw [he n hn];split <;> decide)
  have hcount:(∑ n∈S,if n.factorization 2=D.factorization 2 then 1 else 0)=(S.filter (fun n=>n.factorization 2=D.factorization 2)).card:=by
    rw [←Finset.sum_filter]
    simp
  simpa [Nat.ModEq,hcount] using hmod

/-- If an odd prime row has a fixed cleared quotient, its
parity equals the number of selected top binary carriers mod 2. -/
theorem odd_row_quotient_parity (D p q:ℕ) (S:Finset ℕ) (hD:0<D)
    (hS:∀ n∈S,0<n ∧ n∣D) (hp:p%2=1)
    (hq:∑ n∈S,D/n=p*q) :
    q%2=(S.filter (fun n=>n.factorization 2=D.factorization 2)).card%2 := by
  have hh:=cleared_grid_parity D S hD hS
  rw [hq,Nat.mul_mod,hp,one_mul,Nat.mod_mod] at hh
  exact hh
#print axioms cleared_grid_parity
#print axioms odd_row_quotient_parity
end Erdos287
