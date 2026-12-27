import SingleSiteCarry
import AdaptiveCarry
open scoped BigOperators
namespace Erdos287

/-- One threshold whose quotient is one at the fractional site
eliminates that site without requiring a triangular matrix. -/
theorem single_site_quotient_binary (n d:ℕ) (W:ℕ→ℕ) (x:ℕ→ℚ)
    (hd:d<n) (C:ℕ) (hc:0<C) (hband:C≤W d∧W d<2*C)
    (hx:0≤x d∧x d≤1)
    (hint:∀ j<n,j≠d→∃ z:ℤ,x j=z)
    (hrow:∃ z:ℤ,(∑ j∈Finset.range n,((W j/C:ℕ):ℚ)*x j)=z):
    x d=0∨x d=1:=by
  classical
  have hq:W d/C=1:=by
    have h1:1≤W d/C:=(Nat.le_div_iff_mul_le hc).mpr (by simpa using hband.1)
    have h2:W d/C<2:=(Nat.div_lt_iff_lt_mul hc).mpr (by simpa [Nat.mul_comm] using hband.2)
    omega
  let J:Finset ℕ:=(Finset.range n).erase d
  have hI:∀ j∈J,∃ z:ℤ,x j=z:=by
    intro j hj
    exact hint j (Finset.mem_range.mp (Finset.mem_erase.mp hj).2) (Finset.mem_erase.mp hj).1
  let f:ℕ→ℤ:=fun j=>if h:j∈J then Classical.choose (hI j h) else 0
  have hf:∀ j∈J,x j=f j:=by
    intro j hj
    simp only [f,dite_eq_left hj]
    exact Classical.choose_spec (hI j hj)
  obtain ⟨z,hz⟩:=hrow
  have hsplit:=Finset.sum_erase_add (Finset.range n) (fun j=>((W j/C:ℕ):ℚ)*x j) (Finset.mem_range.mpr hd)
  change (∑ j∈J,((W j/C:ℕ):ℚ)*x j)+((W d/C:ℕ):ℚ)*x d=_ at hsplit
  rw [hz,hq,Nat.cast_one,one_mul] at hsplit
  have hsum:(∑ j∈J,((W j/C:ℕ):ℚ)*x j)=((∑ j∈J,((W j/C:ℕ):ℤ)*f j:ℤ):ℚ):=by
    rw [Int.cast_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Int.cast_mul,Int.cast_natCast,hf j hj]
  rw [hsum] at hsplit
  let A:ℤ:=∑ j∈J,((W j/C:ℕ):ℤ)*f j
  have hA:(A:ℚ)+x d=z:=hsplit
  let k:ℤ:=z-A
  have hk:x d=(k:ℚ):=by
    change x d=((z-A:ℤ):ℚ)
    rw [Int.cast_sub]
    linarith only [hA]
  rw [hk] at hx
  have h0:0≤k:=by exact_mod_cast hx.1
  have h1:k≤1:=by exact_mod_cast hx.2
  rcases (show k=0∨k=1 by omega) with h|h
  · left;simpa [h] using hk
  · right;simpa [h] using hk

/-- A small list of dyadic thresholds covers a bounded weight ratio.
Exact mass and integer remainder carries at those thresholds rule
out any vector with exactly one nonintegral coordinate. -/
theorem bounded_ratio_single_site_carry (n d D L r:ℕ) (W:ℕ→ℕ) (x:ℕ→ℚ)
    (hd:d<n) (hL:0<L) (hW:L≤W d∧W d<L*2^r)
    (hx:0≤x d∧x d≤1)
    (hint:∀ j<n,j≠d→∃ z:ℤ,x j=z)
    (hmass:∑ j∈Finset.range n,(W j:ℚ)*x j=D)
    (hcarry:∀ k<r,∃ z:ℤ,
      ∑ j∈Finset.range n,((W j%(L*2^k):ℕ):ℚ)*x j =
        (D%(L*2^k):ℕ)+((L*2^k:ℕ):ℚ)*(z:ℚ)):
    x d=0∨x d=1:=by
  have hex:∃ k:ℕ,k≤r ∧ W d<L*2^k:=⟨r,le_rfl,hW.2⟩
  let k:=Nat.find hex
  have hk:k≤r ∧ W d<L*2^k:=Nat.find_spec hex
  have hk0:0<k:=by
    by_contra! h
    have he:k=0:=by omega
    rw [he,pow_zero,mul_one] at hk
    omega
  let j:=k-1
  have hj:j<k:=by dsimp [j];omega
  have hjr:j<r:=by omega
  have hlow:L*2^j≤W d:=by
    by_contra! hh
    exact Nat.find_min hex hj ⟨by omega,hh⟩
  have hup:W d<2*(L*2^j):=by
    have he:k=j+1:=by dsimp [j];omega
    rw [he,pow_succ] at hk
    simpa [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using hk.2
  have hc:0<L*2^j:=by positivity
  exact single_site_quotient_binary n d W x hd (L*2^j) hc ⟨hlow,hup⟩ hx hint
    (fractional_carry_implies_quotient n D (L*2^j) W x hc hmass (hcarry j hjr))

#print axioms single_site_quotient_binary
#print axioms bounded_ratio_single_site_carry
end Erdos287
