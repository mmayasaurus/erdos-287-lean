import Mathlib.Tactic
open scoped BigOperators
namespace Erdos287
/-- A row whose possible mass differences lose a prime-power digit
can be removed from that digit's arithmetic. Only the surviving
row's correction must match the global target. -/
theorem private_digit_of_difference_grids {I:Type*} [Fintype I] [DecidableEq I]
    (m r:I→ℤ) (g:I→ℤ) (i:I) (Q D:ℤ)
    (hm:∑ j,m j=D) (hgrid:∀ j,g j∣m j-r j)
    (hprivate:∀ j≠i,Q∣g j):
    Q∣D-(∑ j,r j)-(m i-r i) := by
  have hd:Q∣∑ j∈Finset.univ.erase i,(m j-r j):=
    Finset.dvd_sum (fun j hj=>dvd_trans (hprivate j (Finset.mem_erase.mp hj).1) (hgrid j))
  have hsum:∑ j,(m j-r j)=D-∑ j,r j:=by rw [Finset.sum_sub_distrib,hm]
  have hp:=Finset.sum_erase_add (s:=Finset.univ) (f:=fun j=>m j-r j) (Finset.mem_univ i)
  rw [hsum] at hp
  have he:D-(∑ j,r j)-(m i-r i)=∑ j∈Finset.univ.erase i,(m j-r j):=by linarith
  rw [he]
  exact hd
/-- A private digit yields a congruence on the normalized integer
row coefficient, e.g. the quotient after eliminating a high prime. -/
theorem private_digit_quotient {I:Type*} [Fintype I] [DecidableEq I]
    (m r:I→ℤ) (g:I→ℤ) (i:I) (Q D k:ℤ)
    (hm:∑ j,m j=D) (hgrid:∀ j,g j∣m j-r j)
    (hprivate:∀ j≠i,Q∣g j) (he:m i-r i=g i*k)
    (hcop:Int.gcd (g i) Q=1) :
    Q∣D-(∑ j,r j)-g i*k := by
  rw [←he]
  exact private_digit_of_difference_grids m r g i Q D hm hgrid hprivate
#print axioms private_digit_of_difference_grids
#print axioms private_digit_quotient
end Erdos287

