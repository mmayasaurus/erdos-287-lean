import Mathlib.Tactic
namespace Erdos287
/-- The natural potential is reciprocal singleton size, not a fixed
multiplicative contraction. A harmonic partner lowers M/x by at least
one before the adjacent-contact error is accounted for. -/
theorem inverse_harmonic_drop (M x y z : ℚ)
    (hM : 0<M) (hx : 0<x) (hy : 0<y) (hz : 0<z)
    (hzb : z≤M) (he : x*(y+z)=y*z) :
    M/y ≤ M/x-1 := by
  have e : 1/x=1/y+1/z := by field_simp; nlinarith
  have hz' : (1:ℚ)/M≤1/z := one_div_le_one_div_of_le hz hzb
  have hh := mul_le_mul_of_nonneg_left hz' hM.le
  have h1 : M*(1/M)=1 := by field_simp
  rw [h1] at hh
  rw [div_eq_mul_inv,div_eq_mul_inv]
  simp only [one_div] at e hh
  nlinarith only [congrArg (M*·) e,hh]

theorem inverse_contact_drop (M a X x y z : ℚ)
    (hM : 0<M) (ha : 0<a) (hX : a≤X)
    (hx : 0<x) (hy : 0<y) (hz : 0<z) (hzb : z≤M)
    (he : x*(y+z)=y*z) (hcontact : y≤X+1) :
    M/X ≤ M/x-1+M/(a*(a+1)) := by
  have hpos : 0<X := ha.trans_le hX
  have hpos2 : 0<X+1 := by positivity
  have h1 := inverse_harmonic_drop M x y z hM hx hy hz hzb he
  have h2 : M/(X+1)≤M/y := div_le_div_of_nonneg_left hM.le hy hcontact
  have hd : M/X-M/(X+1)=M/(X*(X+1)) := by field_simp; ring
  have hp : a*(a+1)≤X*(X+1) := by gcongr
  have h3 : M/(X*(X+1))≤M/(a*(a+1)) :=
    div_le_div_of_nonneg_left hM.le (by positivity) hp
  linarith

theorem potential_chain_bound (f : ℕ→ℚ) (err : ℚ) (n : ℕ)
    (h : ∀ i<n, f (i+1)≤f i-1+err) :
    f n ≤ f 0-(n:ℚ)*(1-err) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := ih (fun i hi=>h i (by omega))
    have h2 := h n (by omega)
    push_cast
    nlinarith

/-- For singleton potential in (2,7.4], contact error ≤.074,
six monotone edges are impossible. -/
theorem harmonic_potential_depth (f : ℕ→ℚ) (err : ℚ) (n : ℕ)
    (he : err≤74/1000)
    (hf : ∀ i≤n,2<f i ∧ f i≤74/10)
    (h : ∀ i<n,f (i+1)≤f i-1+err) : n<6 := by
  by_contra! hn
  have hp := potential_chain_bound f err 6 (fun i hi=>h i (by omega))
  have h0 := (hf 0 (by omega)).2
  have h6 := (hf 6 hn).1
  norm_num at hp
  linarith

#print axioms inverse_contact_drop
#print axioms harmonic_potential_depth
end Erdos287
