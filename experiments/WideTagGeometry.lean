import RoughCollisionChoice
import VariableTagGeometry
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 600000
set_option maxRecDepth 3000
/-- Spend a fixed fraction of the layer width on quotient choice.
This replaces the old square-root-width window by a window of
length comparable to Q/2^e. -/
theorem rough_wide_tag_geometry (Q W Y e:ℕ)
    (he:0<e) (hW:0<W)
    (hdt:2^e≤Q*W/2^e)
    (hbuf:5*Y*W<2^e)
    (hsize:10000000*(W+1)≤(Q/2^e).sqrt) :
    ∃ T H:ℕ,0<H∧2^e≤T∧Y*T<Q∧32*(2*T.sqrt+1)≤H∧
      Q*(2*W)/2^e+210*H+1≤T∧2*(2^e*(210*H+1))<Q∧
      T≤5*(Q*W/2^e)∧4000*2^e*H≤Q∧Q≤8000*2^e*H := by
  let d:=2^e
  let X:=Q/d
  let Z:=Q*W/d
  let H:=X/4000
  let T:=4*Z+210*H+10
  have hd:0<d:=by dsimp [d];positivity
  have hs:10000000*(W+1)≤X.sqrt:=hsize
  have hsq:X.sqrt^2≤X:=by simpa [pow_two] using Nat.sqrt_le X
  have hXbig:8000≤X:=by nlinarith only [hs,hsq]
  have hX:0<X:=by omega
  have hZ: X≤Z:=Nat.div_le_div_right (by simpa using Nat.mul_le_mul_left Q (show 1≤W by omega))
  have hZ0:0<Z:=hX.trans_le hZ
  have hH:0<H:=Nat.div_pos (by omega) (by decide)
  have hHlo:X≤8000*H:=by
    have hh:=Nat.div_add_mod X 4000
    have hr:=Nat.mod_lt X (by decide:0<4000)
    change X≤8000*(X/4000)
    omega
  have hHhi:4000*H≤X:=Nat.mul_div_le _ _
  have hT:T≤5*Z:=by dsimp only [T];omega
  have hQhi:Q<(X+1)*d:=(Nat.div_lt_iff_lt_mul hd).mp (by dsimp [X];omega)
  have hQlo:X*d≤Q:=Nat.div_mul_le_self _ _
  have hHhiQ:4000*d*H≤Q:=by
    have hh:=Nat.mul_le_mul_right d hHhi
    nlinarith only [hh,hQlo]
  have hHloQ:Q≤8000*d*H:=by
    have h: X+1≤8000*H:=by
      have hh:=Nat.div_add_mod X 4000
      have hr:=Nat.mod_lt X (by decide:0<4000)
      change X+1≤8000*(X/4000)
      omega
    have hh:=Nat.mul_le_mul_right d h
    nlinarith only [hQhi,hh]
  have hsep:2*(d*(210*H+1))<Q:=by
    have hh:2*(210*H+1)<4000*H:=by omega
    have hh':2*(d*(210*H+1))<4000*d*H:=by
      have h:=Nat.mul_lt_mul_of_pos_left hh hd
      nlinarith only [h]
    exact hh'.trans_le hHhiQ
  have hZmul:Z*d≤Q*W:=Nat.div_mul_le_self _ _
  have hYT:Y*T<Q:=by
    have h1:(5*Y*W)*Z<d*Z:=Nat.mul_lt_mul_of_pos_right hbuf hZ0
    have h2:(Y*T)*W≤(5*Y*W)*Z:=by
      have hh:=Nat.mul_le_mul_left (Y*W) hT
      nlinarith only [hh]
    exact Nat.lt_of_mul_lt_mul_right (h2.trans_lt (h1.trans_le (by simpa [mul_comm] using hZmul)))
  have hZhi:Z≤(X+1)*W:=by
    apply Nat.div_le_of_le_mul
    have hh:=Nat.mul_le_mul_right W hQhi.le
    nlinarith only [hh]
  have hwide:32*(2*T.sqrt+1)≤H:=by
    have hTbig:T≤5*(X+1)*W:=hT.trans (by simpa [mul_assoc] using Nat.mul_le_mul_left 5 hZhi)
    have hsplus:X.sqrt+1≤2*X.sqrt:=by omega
    have hXhi:X<(X.sqrt+1)^2:=Nat.sqrt_lt'.mp (by omega)
    have hXhi' : X+1≤4*X.sqrt^2:=by
      have hm:=Nat.pow_le_pow_left hsplus 2
      nlinarith only [hm,hXhi]
    have hT2:T≤20*X.sqrt^2*W:=by
      have hh:=Nat.mul_le_mul_right (5*W) hXhi'
      nlinarith only [hTbig,hh]
    have hWbound:W≤W^2:=by simpa [pow_two] using Nat.le_mul_of_pos_right W hW
    have hT3:T≤(5*X.sqrt*(W+1))^2:=by
      have hh:=Nat.mul_le_mul_left (20*X.sqrt^2) hWbound
      nlinarith only [hT2,hh]
    have hsT:T.sqrt≤5*X.sqrt*(W+1):=Nat.lt_succ_iff.mp (Nat.sqrt_lt'.mpr (hT3.trans_lt (Nat.pow_lt_pow_left (Nat.lt_succ_self _) (by decide))))
    have hlin:32*(2*T.sqrt+1)≤ 320*X.sqrt*(W+1)+32:=by nlinarith only [hsT]
    have hlin2:8000*(320*X.sqrt*(W+1)+32)≤X.sqrt^2:=by
      have hh:=Nat.mul_le_mul_right X.sqrt hs
      nlinarith only [hh,hs,hW]
    have hh:=Nat.mul_le_mul_left 8000 hlin
    -- the constant 1,000,000 is strengthened below if necessary
    have hXbound:8000*(32*(2*T.sqrt+1))≤X:=hh.trans (hlin2.trans hsq)
    exact Nat.le_of_mul_le_mul_left (hXbound.trans hHlo) (by decide)
  have hdiv:Q*W<(Z+1)*d:=(Nat.div_lt_iff_lt_mul hd).mp (by dsimp [Z];omega)
  have hdiv2:Q*(2*W)<(2*Z+2)*d:=by
    have hh:=Nat.mul_lt_mul_of_pos_left hdiv (by decide:0<2)
    nlinarith only [hh]
  have hquot:Q*(2*W)/d<2*Z+2:=(Nat.div_lt_iff_lt_mul hd).mpr hdiv2
  refine ⟨T,H,hH,?_,hYT,hwide,?_,hsep,hT,hHhiQ,hHloQ⟩
  · change d≤T
    change d≤Z at hdt
    change d≤4*Z+210*H+10
    omega
  · change Q*(2*W)/d+210*H+1≤T
    have hle:Q*(2*W)/d≤4*Z+9:=hquot.le.trans (by omega)
    calc
      _≤(4*Z+9)+210*H+1:=Nat.add_le_add_right (Nat.add_le_add_right hle _) _
      _=T:=by dsimp only [T];ring
#print axioms rough_wide_tag_geometry
end Erdos287
