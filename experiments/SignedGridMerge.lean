import Mathlib.Tactic
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 300000

/-- Every interval of width at least a lattice step contains a point
of each given translate of the lattice. -/
theorem translated_grid_interval (x l u h : ℚ) (hh:0<h) (hw:l+h≤u) :
    ∃ k:ℤ, l≤x+k*h ∧ x+k*h≤u := by
  let k := ⌈(l-x)/h⌉
  have h1 := Int.le_ceil ((l-x)/h)
  have h2 := Int.ceil_lt_add_one ((l-x)/h)
  have h3 := (div_le_iff₀ hh).mp h1
  have h4 := (lt_div_iff₀ hh).mp (show (k:ℚ)-1<(l-x)/h by dsimp [k];linarith)
  refine ⟨k,?_,?_⟩
  · dsimp [k] at *
    linarith
  · nlinarith only [h4,hw]

/-- Rational-grid interval addition (Li–Zhang, arXiv:2612.04037,
Lemma 4.1). The sign of either interval endpoint is unrestricted.
Thus the lemma is applicable to signed correction menus, not only
positive reciprocal sums. -/
theorem signed_grid_merge (q1 q2:ℕ) (hq1:0<q1) (hq2:0<q2)
    (a1 b1 a2 b2 t:ℚ)
    (hw1:a1+(1:ℚ)/(q1.gcd q2)≤b1)
    (hw2:a2+(1:ℚ)/(q1.gcd q2)≤b2)
    (htlo:a1+a2+(1:ℚ)/(q1.gcd q2)≤t)
    (hthi:t+(1:ℚ)/(q1.gcd q2)≤b1+b2)
    (ht:∃ z:ℤ,(q1.lcm q2:ℚ)*t=z) :
    ∃ x y:ℚ, x+y=t ∧ a1≤x ∧ x≤b1 ∧ a2≤y ∧ y≤b2 ∧
      (∃ z:ℤ,(q1:ℚ)*x=z) ∧ (∃ z:ℤ,(q2:ℚ)*y=z) := by
  let g:=q1.gcd q2
  let Q:=q1.lcm q2
  have hg:0<g:=Nat.gcd_pos_of_pos_left _ hq1
  have hgR:0<(g:ℚ):=by exact_mod_cast hg
  have hQ:0<Q:=Nat.lcm_pos hq1 hq2
  have hQR:0<(Q:ℚ):=by exact_mod_cast hQ
  have hq1R:0<(q1:ℚ):=by exact_mod_cast hq1
  have hq2R:0<(q2:ℚ):=by exact_mod_cast hq2
  have hprod:(g:ℚ)*Q=(q1:ℚ)*q2:=by exact_mod_cast Nat.gcd_mul_lcm q1 q2
  obtain ⟨z,hz⟩:=ht
  let x0:ℚ:=(z:ℚ)*(Nat.gcdB q1 q2:ℚ)/q1
  let y0:ℚ:=(z:ℚ)*(Nat.gcdA q1 q2:ℚ)/q2
  have hab:(g:ℚ)=(q1:ℚ)*(Nat.gcdA q1 q2:ℚ)+(q2:ℚ)*(Nat.gcdB q1 q2:ℚ):=by
    exact_mod_cast Nat.gcd_eq_gcd_ab q1 q2
  have hxy:x0+y0=t:=by
    have hEq:(x0+y0)*((q1:ℚ)*q2)=(z:ℚ)*g:=by
      dsimp [x0,y0]
      field_simp
      linear_combination -(z:ℚ)*hab
    have ht' : t*((q1:ℚ)*q2)=(z:ℚ)*g:=by
      rw [←hprod]
      change (Q:ℚ)*t=z at hz
      calc
        _=(Q*t)*g:=by ring
        _=_:=by rw [hz]
    exact (mul_right_cancel₀ (by positivity : (q1:ℚ)*q2≠0)) (hEq.trans ht'.symm)
  let l:=max a1 (t-b2)
  let u:=min b1 (t-a2)
  have hw:l+(1:ℚ)/g≤u:=by
    dsimp [l,u]
    apply le_min
    · rw [←max_add_add_right];apply max_le <;> linarith
    · rw [←max_add_add_right];apply max_le <;> linarith
  obtain ⟨k,hkl,hku⟩:=translated_grid_interval x0 l u (1/g) (by positivity) hw
  let x:=x0+k*(1/g)
  let y:=y0-k*(1/g)
  have hsum:x+y=t:=by dsimp [x,y];linarith only [hxy]
  have hx1:a1≤x:=(le_max_left _ _).trans hkl
  have hx2:x≤b1:=hku.trans (min_le_left _ _)
  have hy1:a2≤y:=by have h:=hku.trans (min_le_right b1 (t-a2));change x≤t-a2 at h;linarith
  have hy2:y≤b2:=by have h: t-b2≤x:=(le_max_right _ _).trans hkl;linarith
  obtain ⟨v,hv⟩:=Nat.gcd_dvd_left q1 q2
  obtain ⟨w,hw'⟩:=Nat.gcd_dvd_right q1 q2
  have hvR:(q1:ℚ)=g*v:=by exact_mod_cast hv
  have hwR:(q2:ℚ)=g*w:=by exact_mod_cast hw'
  refine ⟨x,y,hsum,hx1,hx2,hy1,hy2,⟨z*Nat.gcdB q1 q2+k*v,?_⟩,⟨z*Nat.gcdA q1 q2-k*w,?_⟩⟩
  · push_cast
    dsimp [x,x0]
    have h : (q1:ℚ)/g=v := (div_eq_iff hgR.ne').mpr (by simpa [mul_comm] using hvR)
    calc
      _=(z:ℚ)*(Nat.gcdB q1 q2:ℚ)+(k:ℚ)*((q1:ℚ)/g):=by field_simp
      _=_:=by rw [h]
  · push_cast
    dsimp [y,y0]
    have h : (q2:ℚ)/g=w := (div_eq_iff hgR.ne').mpr (by simpa [mul_comm] using hwR)
    calc
      _=(z:ℚ)*(Nat.gcdA q1 q2:ℚ)-(k:ℚ)*((q2:ℚ)/g):=by field_simp
      _=_:=by rw [h]

#print axioms translated_grid_interval
#print axioms signed_grid_merge
end Erdos287
