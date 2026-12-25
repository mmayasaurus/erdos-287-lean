module
public import Mathlib.Tactic
@[expose] public section
namespace Erdos287

def flipRational (x : ℚ) : ℚ := 1/x-1/(x+1)

/-- Same sum and same adjacent-switch mass determine an unordered pair.
The proof is algebraic; positivity excludes the other factor. -/
theorem flip_pair_sum_rigid (a b c d : ℚ)
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d)
    (hs : a+b=c+d)
    (hm : flipRational a+flipRational b=flipRational c+flipRational d) :
    (a=c∧b=d)∨(a=d∧b=c) := by
  have hpos : 0<a+1 ∧ 0<b+1 ∧ 0<c+1 ∧ 0<d+1 := by exact ⟨by positivity,by positivity,by positivity,by positivity⟩
  have hp : a*b=c*d := by
    by_contra hne
    let P := a*b
    let Q := c*d
    let S := a+b
    have hP : 0<P := mul_pos ha hb
    have hQ : 0<Q := mul_pos hc hd
    have hS : 0<S := add_pos ha hb
    have h1 : flipRational a+flipRational b=S/P-(S+2)/(P+S+1) := by
      unfold flipRational P S
      field_simp
      <;> ring
    have h2 : flipRational c+flipRational d=S/Q-(S+2)/(Q+S+1) := by
      unfold flipRational Q S
      rw [hs]
      field_simp
      <;> ring
    rw [h1,h2] at hm
    have h3 : (Q-P)*(S/(P*Q)-(S+2)/((P+S+1)*(Q+S+1)))=0 := by
      have hpne : P≠0 := ne_of_gt hP
      have hqne : Q≠0 := ne_of_gt hQ
      have hps : P+S+1≠0 := by positivity
      have hqs : Q+S+1≠0 := by positivity
      calc
        _ = (S/P-(S+2)/(P+S+1))-(S/Q-(S+2)/(Q+S+1)) := by field_simp; ring
        _ = 0 := sub_eq_zero.mpr hm
    have hfac : S/(P*Q)=(S+2)/((P+S+1)*(Q+S+1)) :=
      sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_left (sub_ne_zero.mpr (Ne.symm hne)))
    -- S^2≥4P and S^2≥4Q; hence S*(P+Q)≥2P*Q/(?) directly use S^2≥4P.
    have hsP : 4*P≤S^2 := by dsimp [P,S]; nlinarith [sq_nonneg (a-b)]
    have hsQ : 4*Q≤S^2 := by dsimp [Q,S]; rw [hs]; nlinarith [sq_nonneg (c-d)]
    have h4 := (div_eq_div_iff (show P*Q≠0 by positivity) (show (P+S+1)*(Q+S+1)≠0 by positivity)).mp hfac
    have hPQ : 0≤P*(S^2-4*Q) := mul_nonneg hP.le (by linarith)
    have hSP : 0<S*(S+1)^2 := by positivity
    have hSQ : 0≤S*(Q*(S+1)) := by positivity
    have hPP : 0≤S*P := by positivity
    nlinarith
  have hfact : (a-c)*(a-d)=0 := by nlinarith
  rcases mul_eq_zero.mp hfact with h|h
  · left; constructor <;> linarith
  · right; constructor <;> linarith

#print axioms flip_pair_sum_rigid
end Erdos287
