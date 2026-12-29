import RoughSupplyAssembly
namespace Erdos287
set_option maxHeartbeats 1000000
theorem rough_window_parameters_tagged (Q W Y:ℕ)
    (hW:0<W)
    (hsize:100000*(W+1)≤(Nat.sqrt (Q*W)).sqrt)
    (hbuf:5*Y*W<Nat.sqrt (Q*W)):
    ∃ e T H:ℕ,e=Nat.log 2 (Nat.sqrt (Q*W))∧0<e∧0<H∧2^e≤T∧Y*T<Q∧
       8*(2*T.sqrt+1)≤H∧Q*(2*W)/2^e+210*H+1≤T∧
       2*(2^e*(210*H+1))<Q∧
       2^e≤Nat.sqrt (Q*W)∧Q*W<4*(2^e)^2∧T≤5*Nat.sqrt (Q*W) := by
  let X:=Nat.sqrt (Q*W)
  let Z:=X.sqrt
  let e:=Nat.log 2 X
  let H:=100*(Z+1)
  let T:=4*X+210*H+10
  have hZ:100000*(W+1)≤Z:=hsize
  have hZsq:Z^2≤X:=by simpa [Z,pow_two] using Nat.sqrt_le X
  have hXsq:X^2≤Q*W:=by simpa [X,pow_two] using Nat.sqrt_le (Q*W)
  have hX:4≤X:=by nlinarith only [hZsq,hZ]
  have hX0:0<X:=by omega
  have he:0<e:=Nat.le_log_of_pow_le (by decide:1<2) (show 2^1≤X by simpa using (show 2≤X by omega))
  have hd:2^e≤X:=Nat.pow_log_le_self _ hX0.ne'
  have hd0:0<2^e:=pow_pos (by decide) _
  have hdhi:X<2*2^e:=by
    have hh:=Nat.lt_pow_succ_log_self (by decide:1<2) X
    rw [pow_succ,Nat.mul_comm] at hh
    exact hh
  have hXsq':Q*W<(X+1)^2:=Nat.sqrt_lt'.mp (by dsimp [X];omega)
  have hQW:Q*W<4*(2^e)^2:=by
    have hs:(X+1)^2≤(2*2^e)^2:=Nat.pow_le_pow_left (by omega) _
    exact hXsq'.trans_le (by convert hs using 1 <;> ring)
  have hT: T≤5*X:=by
    dsimp [T,H]
    nlinarith only [hZsq,hZ]
  have hwide:8*(2*T.sqrt+1)≤H:=by
    have hZhi:X<(Z+1)^2:=Nat.sqrt_lt'.mp (by dsimp [Z];omega)
    have hT2:T<(3*(Z+1))^2:=by nlinarith only [hZhi,hT]
    have hs:T.sqrt<3*(Z+1):=Nat.sqrt_lt'.mpr hT2
    dsimp [H]
    omega
  have hbuf':Y*T<Q:=by
    have h1:5*Y*W<X:=hbuf
    have h2:(5*Y*W)*X<X^2:=by
      simpa [pow_two] using Nat.mul_lt_mul_of_pos_right h1 hX0
    have h3:(Y*T)*W≤(5*Y*W)*X:=by
      have hm:=Nat.mul_le_mul_left (Y*W) hT
      nlinarith only [hm]
    exact Nat.lt_of_mul_lt_mul_right (h3.trans_lt (h2.trans_le hXsq))
  have hsep:2*(2^e*(210*H+1))<Q:=by
    have hz0:0<Z:=by omega
    have h2:2*(210*H+1)*W<Z^2:=by
      dsimp [H]
      nlinarith only [hZ,Nat.mul_le_mul_right Z hZ,hW]
    have h3:2*(210*H+1)*W<X:=h2.trans_le hZsq
    have h4:(2*(210*H+1)*W)*X<X^2:=by
      simpa [pow_two] using Nat.mul_lt_mul_of_pos_right h3 hX0
    have h5:2*(2^e*(210*H+1))*W≤(2*(210*H+1)*W)*X:=by
      have hh:=Nat.mul_le_mul_left (2*(210*H+1)*W) hd
      nlinarith only [hh]
    exact Nat.lt_of_mul_lt_mul_right (h5.trans_lt (h4.trans_le hXsq))
  have hc:Q*(2*W)<(4*X+8)*2^e:=by
    have h1:2*(Q*W)<2*(X+1)^2:=Nat.mul_lt_mul_of_pos_left hXsq' (by decide)
    have h2:2*(X+1)^2≤(4*X+8)*2^e:=by
      have hh:=Nat.mul_le_mul_left (2*X+4) (show X+1≤2*2^e by omega)
      nlinarith only [hh]
    nlinarith only [h1,h2]
  have hc':Q*(2*W)/2^e<4*X+8:=(Nat.div_lt_iff_lt_mul hd0).2 hc
  have hH:0<H:=by dsimp [H];positivity
  have hdT:2^e≤T:=by dsimp [T];omega
  have hhi:Q*(2*W)/2^e+210*H+1≤T:=by
    change Q*(2*W)/2^e+210*H+1≤4*X+210*H+10
    have hh:Q*(2*W)/2^e≤4*X+9:=hc'.le.trans (by omega)
    calc
      _≤(4*X+9)+210*H+1:=Nat.add_le_add_right (Nat.add_le_add_right hh _) _
      _=_:=by ring
  exact ⟨e,T,H,rfl,he,hH,hdT,hbuf',hwide,hhi,hsep,hd,hQW,hT⟩


#print axioms rough_window_parameters_tagged
end Erdos287
