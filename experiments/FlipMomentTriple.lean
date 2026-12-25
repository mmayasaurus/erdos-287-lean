module
public import FlipMomentPair
@[expose] public section
namespace Erdos287

def flipTriple (a b c : ℚ) : ℚ :=
  flipRational a+flipRational b+flipRational c

def flipTripleForm (S T R : ℚ) : ℚ :=
  T/R-(T+2*S+3)/(R+1+S+T)

theorem flip_triple_formula (a b c : ℚ) (ha : 0<a) (hb : 0<b) (hc : 0<c) :
    flipTriple a b c=flipTripleForm (a+b+c) (a*b+a*c+b*c) (a*b*c) := by
  unfold flipTriple flipRational flipTripleForm
  field_simp
  <;> ring

/-- Fixed first two elementary symmetric coefficients and exact flip
mass determine the product of any positive triple. -/
theorem flip_triple_product_rigid (a b c d e f : ℚ)
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d) (he : 0<e) (hf : 0<f)
    (hs : a+b+c=d+e+f) (ht : a*b+a*c+b*c=d*e+d*f+e*f)
    (hm : flipTriple a b c=flipTriple d e f) :
    a*b*c=d*e*f := by
  let S := a+b+c
  let T := a*b+a*c+b*c
  let R := a*b*c
  let Q := d*e*f
  let C := 1+S+T
  let H := T+2*S+3
  have hS : 0<S := by dsimp [S]; positivity
  have hT : 0<T := by dsimp [T]; positivity
  have hR : 0<R := by dsimp [R]; positivity
  have hQ : 0<Q := by dsimp [Q]; positivity
  have hC : 0<C := by dsimp [C]; positivity
  have hH : 0<H := by dsimp [H]; positivity
  have h1 := flip_triple_formula a b c ha hb hc
  have h2 := flip_triple_formula d e f hd he hf
  rw [←hs,←ht] at h2
  rw [h1,h2] at hm
  have hmass : T/R-H/(R+C)=T/Q-H/(Q+C) := by
    simpa only [S,T,R,Q,C,H,flipTripleForm,←add_assoc] using hm
  have hrec : T/R=1/a+1/b+1/c := by
    dsimp [T,R]
    field_simp
    <;> ring
  have hrec' : H/(R+C)=1/(a+1)+1/(b+1)+1/(c+1) := by
    dsimp [H,T,R,C,S]
    field_simp
    <;> ring
  have hrec_lt (x : ℚ) (hx : 0<x) : 1/(x+1)<1/x := by
    apply (div_lt_div_iff₀ (by positivity) hx).mpr
    linarith
  have hl : H/(R+C)<T/R := by
    rw [hrec,hrec']
    linarith [hrec_lt a ha,hrec_lt b hb,hrec_lt c hc]
  have hr : H/((R+C)*(Q+C))<T/(R*Q) := by
    have hdiv := div_lt_div_of_pos_right hl (show 0<Q+C by positivity)
    have hdiv' : (T/R)/(Q+C)<(T/R)/Q := by
      apply div_lt_div_of_pos_left (by positivity) hQ
      linarith
    simpa [div_div] using hdiv.trans hdiv'
  have heq : (Q-R)*(T/(R*Q)-H/((R+C)*(Q+C)))=0 := by
    calc
      _=(T/R-H/(R+C))-(T/Q-H/(Q+C)) := by field_simp;ring
      _=0 := sub_eq_zero.mpr hmass
  have hz := (mul_eq_zero.mp heq).resolve_right (sub_ne_zero.mpr (ne_of_gt hr))
  exact (sub_eq_zero.mp hz).symm

/-- The same first and second moments force equality of the second
elementary symmetric coefficient. -/
theorem triple_second_symmetric (a b c d e f : ℚ)
    (hs : a+b+c=d+e+f) (h2 : a^2+b^2+c^2=d^2+e^2+f^2) :
    a*b+a*c+b*c=d*e+d*f+e*f := by
  have h := congrArg (fun x : ℚ=>x^2) hs
  nlinarith

/-- Equal moment-constrained flip mass fixes the entire cubic, so
every root belongs to the other triple. -/
theorem flip_triple_roots_rigid (a b c d e f : ℚ)
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d) (he : 0<e) (hf : 0<f)
    (hs : a+b+c=d+e+f) (h2 : a^2+b^2+c^2=d^2+e^2+f^2)
    (hm : flipTriple a b c=flipTriple d e f) :
    ∀ x : ℚ,(x=a∨x=b∨x=c)↔(x=d∨x=e∨x=f) := by
  have ht:=triple_second_symmetric a b c d e f hs h2
  have hr:=flip_triple_product_rigid a b c d e f ha hb hc hd he hf hs ht hm
  intro x
  have hp : (x-a)*(x-b)*(x-c)=(x-d)*(x-e)*(x-f) := by
    have hh : (x-a)*(x-b)*(x-c)=x^3-(a+b+c)*x^2+(a*b+a*c+b*c)*x-a*b*c := by ring
    rw [hh,hs,ht,hr]
    ring
  have hz : ((x-a)*(x-b)*(x-c)=0) ↔ ((x-d)*(x-e)*(x-f)=0) := by rw [hp]
  simpa [mul_eq_zero,sub_eq_zero,or_assoc] using hz

/-- A prescribed rational mass determines a quadratic in the
product. This permits a table-free necessary discriminant test. -/
theorem flip_triple_product_equation (a b c F : ℚ)
    (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (hm : flipTriple a b c=F) :
    let S := a+b+c
    let T := a*b+a*c+b*c
    let R := a*b*c
    let C := 1+S+T
    F*R^2+(F*C+2*S+3)*R-T*C=0 := by
  dsimp only
  have h:=flip_triple_formula a b c ha hb hc
  rw [hm] at h
  unfold flipTripleForm at h
  field_simp at h
  nlinarith [h]

/-- A natural-number triple with prescribed rational mass A/B
gives an explicit integer square discriminant. -/
theorem flip_triple_discriminant (a b c A B : ℕ)
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (hB : 0<B)
    (hm : flipTriple a b c=(A:ℚ)/B) :
    let S := a+b+c
    let T := a*b+a*c+b*c
    let R := a*b*c
    let C := 1+S+T
    (2*A*R+A*C+B*(2*S+3))^2=(A*C+B*(2*S+3))^2+4*A*B*T*C := by
  dsimp only
  have ha' : (0:ℚ)<a := by exact_mod_cast ha
  have hb' : (0:ℚ)<b := by exact_mod_cast hb
  have hc' : (0:ℚ)<c := by exact_mod_cast hc
  have hB' : (B:ℚ)≠0 := by positivity
  have h := flip_triple_product_equation a b c ((A:ℚ)/B) ha' hb' hc' hm
  dsimp only at h
  field_simp at h
  have h' : ((2*A*(a*b*c)+A*(1+(a+b+c)+(a*b+a*c+b*c))+B*(2*(a+b+c)+3):ℕ):ℚ)^2 =
      ((A*(1+(a+b+c)+(a*b+a*c+b*c))+B*(2*(a+b+c)+3):ℕ):ℚ)^2+
      4*A*B*(a*b+a*c+b*c)*(1+(a+b+c)+(a*b+a*c+b*c)) := by
    push_cast
    have hh := congrArg (fun z : ℚ=>4*(A:ℚ)*z) h
    nlinarith [hh]
  exact_mod_cast h'

/-- The moment fiber of (1,5,6) and (2,3,7) cannot realize
the midpoint of their exact flip masses. The discriminant lies
strictly between consecutive squares. -/
theorem flip_triple_midpoint_excluded (a b c : ℕ)
    (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (hS : a+b+c=12)
    (hT : a*b+a*c+b*c=41) :
    flipTriple a b c≠(33:ℚ)/80 := by
  intro h
  have hd:=flip_triple_discriminant a b c 33 80 ha hb hc (by decide) h
  dsimp only at hd
  rw [hS,hT] at hd
  norm_num at hd
  let z:=66*(a*b*c)+33*54+80*27
  have hz : z^2=38919204 := by
    dsimp [z]
    omega
  by_cases hle : z≤6238
  · have hh:=Nat.pow_le_pow_left hle 2
    rw [hz] at hh
    omega
  · have hh:=Nat.pow_le_pow_left (show 6239≤z by omega) 2
    rw [hz] at hh
    omega

#print axioms flip_triple_midpoint_excluded
#print axioms flip_triple_product_equation
#print axioms flip_triple_discriminant
#print axioms flip_triple_formula
#print axioms flip_triple_product_rigid
#print axioms flip_triple_roots_rigid
end Erdos287
