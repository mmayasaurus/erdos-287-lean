module
public import APHeightSharper
public import Mathlib.Tactic.Linarith
@[expose] public section
namespace Erdos287
/-- A resultant-style identity gives tighter cancellation for arithmetic
progressions: the gcd of their product and pair-sum divides 2*d^4. -/
theorem AP_cancellation_resultant (n d : ℕ) (hnd : d<n) :
    Nat.gcd ((n-d)*n*(n+d)) ((n-d)*n+(n-d)*(n+d)+n*(n+d)) ∣ 2*d^4 := by
  let A := (n-d)*n*(n+d)
  let N := (n-d)*n+(n-d)*(n+d)+n*(n+d)
  have hA : A + n*d^2 = n^3 := by
    dsimp [A]; have h : n-d+d=n := Nat.sub_add_cancel (by omega)
    nlinarith [congrArg (fun z : ℕ => z*n*(n+d)) h]
  have hN : N + d^2 = 3*n^2 := by
    dsimp [N]; have h : n-d+d=n := Nat.sub_add_cancel (by omega)
    nlinarith [congrArg (fun z : ℕ => z*n) h,congrArg (fun z : ℕ => z*(n+d)) h]
  let G := Nat.gcd A N
  have hdA : G∣A := Nat.gcd_dvd_left _ _
  have hdN : G∣N := Nat.gcd_dvd_right _ _
  have e : n*N=3*A+2*n*d^2 := by
    nlinarith [congrArg (fun z : ℕ => n*z) hN]
  have hdiv : G∣2*n*d^2 := by
    have h := dvd_mul_of_dvd_right hdN n
    rw [e] at h
    exact (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right hdA 3)).mpr h
  have h1 : G∣Nat.gcd N (n*(2*d^2)) :=
    Nat.dvd_gcd hdN (by simpa [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using hdiv)
  have h2 := Nat.gcd_mul_right_dvd_mul_gcd N n (2*d^2)
  have h3 : Nat.gcd N n ∣ d^2 := by
    have hh : Nat.gcd N n ∣ 3*n^2 :=
      dvd_mul_of_dvd_right (dvd_pow (Nat.gcd_dvd_right N n) (by decide : 2≠0)) 3
    rw [← hN] at hh
    exact (Nat.dvd_add_iff_right (Nat.gcd_dvd_left N n)).mpr hh
  exact dvd_trans h1 (dvd_trans h2 (by
    convert Nat.mul_dvd_mul h3 (Nat.gcd_dvd_right N (2*d^2)) using 1 <;> ring))

#print axioms AP_cancellation_resultant
end Erdos287

namespace Erdos287
/-- Stronger bound on the exact denominator of a three-term AP sum,
obtained by the resultant-style identity. -/
theorem AP_resultant_reduced_height (n d : ℕ) (hnd : d<n) (hd : 0<d) :
    (n-d)*n*(n+d) ≤ (2*d^4)*(unitSum [n-d,n,n+d]).den := by
  have hpos : ∀ r∈[n-d,n,n+d],0<r := by
    simp only [List.mem_cons,List.not_mem_nil,or_false]; intro r h
    rcases h with rfl|rfl|rfl <;> omega
  have hD : denom [n-d,n,n+d]=(n-d)*n*(n+d) := by simp [denom]; ac_rfl
  have hN : numer [n-d,n,n+d]=(n-d)*n+(n-d)*(n+d)+n*(n+d) := by
    simp [numer,denom,Nat.mul_add]; ac_rfl
  have hg := Nat.le_of_dvd (by positivity : 0<2*d^4) (AP_cancellation_resultant n d hnd)
  rw [Nat.gcd_comm] at hg
  rw [unitSum_divInt _ hpos, Rat.divInt_ofNat,
    ← Rat.normalize_eq_mkRat (Nat.ne_of_gt (denom_pos _ hpos)), Rat.normalize_eq]
  simp only [Int.natAbs_natCast]
  rw [hD,hN]
  let A := (n-d)*n*(n+d)
  let N := (n-d)*n+(n-d)*(n+d)+n*(n+d)
  change A ≤ _*(A/N.gcd A)
  calc
    A = N.gcd A*(A/N.gcd A) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm
    _ ≤ _ := Nat.mul_le_mul_right _ hg

#print axioms AP_resultant_reduced_height
end Erdos287
