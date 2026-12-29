import RoughTaggedGeometry
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000
/-- The tag is a freely chosen power of two. The rough quotient
lives on the scale QW / 2^e, while the physical displacement remains
strictly less than Q/2. No square-root tag is forced by the geometry. -/
theorem rough_window_variable_tag (Q W Y e:ℕ)
    (he:0<e) (hW:0<W)
    (hsmall:100000*(W+1)≤(Nat.sqrt (Q*W/2^e)))
    (hdt:2^e≤Q*W/2^e) (hbuf:5*Y*W<2^e) :
    ∃ T H:ℕ, 0<H ∧ 2^e≤T ∧ Y*T<Q ∧
      8*(2*T.sqrt+1)≤H ∧ Q*(2*W)/2^e+210*H+1≤T ∧
      2*(2^e*(210*H+1))<Q ∧ T≤5*(Q*W/2^e) := by
  let d:=2^e
  let X:=Q*W/d
  let Z:=X.sqrt
  let H:=100*(Z+1)
  let T:=4*X+210*H+10
  have hd:0<d:=by dsimp [d];positivity
  have hZ:100000*(W+1)≤Z:=hsmall
  have hZsq:Z^2≤X:=by simpa [Z,pow_two] using Nat.sqrt_le X
  have hX0:0<X:=by nlinarith only [hZ,hZsq]
  have hXmul:X*d≤Q*W:=Nat.div_mul_le_self _ _
  have hT:T≤5*X:=by dsimp [T,H]; nlinarith only [hZsq,hZ]
  have hwide:8*(2*T.sqrt+1)≤H:=by
    have hZhi:X<(Z+1)^2:=Nat.sqrt_lt'.mp (by dsimp [Z];omega)
    have hT2:T<(3*(Z+1))^2:=by nlinarith only [hZhi,hT]
    have hs:T.sqrt<3*(Z+1):=Nat.sqrt_lt'.mpr hT2
    dsimp [H];omega
  have hYT:Y*T<Q:=by
    have h1:(5*Y*W)*X<d*X:=Nat.mul_lt_mul_of_pos_right hbuf hX0
    have h2:(Y*T)*W≤(5*Y*W)*X:=by
      have hh:=Nat.mul_le_mul_left (Y*W) hT
      nlinarith only [hh]
    have h3: (Y*T)*W<Q*W:=h2.trans_lt (h1.trans_le (by simpa [mul_comm] using hXmul))
    exact Nat.lt_of_mul_lt_mul_right h3
  have hsep:2*(d*(210*H+1))<Q:=by
    have h2:2*(210*H+1)*W<Z^2:=by
      dsimp [H]
      nlinarith only [hZ,Nat.mul_le_mul_right Z hZ,hW]
    have h3:2*(210*H+1)*W<X:=h2.trans_le hZsq
    have hh:=Nat.mul_lt_mul_of_pos_right h3 hd
    have h4:(2*(d*(210*H+1)))*W<Q*W:=by
      nlinarith only [hh,hXmul]
    exact Nat.lt_of_mul_lt_mul_right h4
  have hdiv:Q*W<(X+1)*d:=by
    apply (Nat.div_lt_iff_lt_mul hd).mp
    dsimp [X];omega
  have hdiv2:Q*(2*W)<(2*X+2)*d:=by
    have hh:=Nat.mul_lt_mul_of_pos_left hdiv (by decide:0<2)
    nlinarith only [hh]
  have hquot:Q*(2*W)/d<2*X+2:=(Nat.div_lt_iff_lt_mul hd).mpr hdiv2
  refine ⟨T,H,by dsimp [H];positivity,?_,hYT,hwide,?_,hsep,hT⟩
  · change d≤T
    change d≤X at hdt
    change d≤4*X+210*H+10;omega
  · change Q*(2*W)/d+210*H+1≤T
    have hle:Q*(2*W)/d≤4*X+9:=hquot.le.trans (by omega)
    calc
      _≤(4*X+9)+210*H+1:=Nat.add_le_add_right (Nat.add_le_add_right hle _) _
      _=T:=by dsimp only [T];ring
#print axioms rough_window_variable_tag
end Erdos287
