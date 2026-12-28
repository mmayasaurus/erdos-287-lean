import RoughFamilyFourierMenu
open scoped BigOperators
namespace Erdos287
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
/-- The two-sided root-scale bound is important for the proper-power
contact sieve: it transfers physical pool width to the dyadic modulus. -/
theorem dyadic_root_scale_two_sided (Q W:ℕ) (hlarge:16≤Q*W):
    ∃ e:ℕ,0<e∧2^e≤Nat.sqrt (Q*W)∧Q*W<4*(2^e)^2 := by
  let X:=Nat.sqrt (Q*W)
  let e:=Nat.log 2 X
  have hX:4≤X:=Nat.le_sqrt.mpr (by simpa using hlarge)
  have hX0:0<X:=by omega
  have he:0<e:=by
    exact Nat.le_log_of_pow_le (by decide:1<2) (show 2^1≤X by simpa using (show 2≤X by omega))
  have hd:2^e≤X:=Nat.pow_log_le_self _ hX0.ne'
  have hdhi:X<2*2^e:=by
    have hh:=Nat.lt_pow_succ_log_self (by decide:1<2) X
    rw [pow_succ,Nat.mul_comm] at hh
    exact hh
  have hXsq:Q*W<(X+1)^2:=Nat.sqrt_lt'.mp (by dsimp [X];omega)
  have hsq:(X+1)^2≤(2*2^e)^2:=Nat.pow_le_pow_left (by omega) _
  exact ⟨e,he,hd,hXsq.trans_le (by convert hsq using 1 <;> ring)⟩

/-- A concrete, fourth-root-sized window supplies the rough quotient
without a short-prime-interval hypothesis. All constants are deliberately
coarse; the premise is automatic when Q grows polynomially and W
only polylogarithmically in the ambient scale. -/
theorem rough_window_parameters (Q W Y:ℕ)
    (hW:0<W)
    (hsize:100000*(W+1)≤(Nat.sqrt (Q*W)).sqrt)
    (hbuf:5*Y*W<Nat.sqrt (Q*W)):
    ∃ e T H:ℕ,0<e∧0<H∧2^e≤T∧Y*T<Q∧
       8*(2*T.sqrt+1)≤H∧Q*(2*W)/2^e+210*H+1≤T∧
       2*(2^e*(210*H+1))<Q∧
       2^e≤Nat.sqrt (Q*W)∧Q*W<4*(2^e)^2 := by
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
  exact ⟨e,T,H,he,hH,hdT,hbuf',hwide,hhi,hsep,hd,hQW⟩
#print axioms dyadic_root_scale_two_sided
#print axioms rough_window_parameters
end Erdos287

namespace Erdos287
/-- A half-layer margin in the physical placement is enough for
all the rough partners, and the physical width implies the needed
dyadic power-contact scale with only a factor four loss. -/
theorem rough_window_physical_transfer (M Q W V U e H C:ℕ)
    (hW:0<W) (hgap:2*(2^e*(210*H+1))<Q)
    (hQW:Q*W<4*(2^e)^2)
    (hscale:M≤C*(Q*W)*(V-U+1))
    (hM:(2*W+1)*Q*V≤M):
    2*Q*V*W+V*2^e*(210*H+1)≤M∧M≤(4*C)*(2^e)^2*(V-U+1) := by
  constructor
  · have h1:=Nat.mul_le_mul_left V hgap.le
    have h2:V*2^e*(210*H+1)≤Q*V:=by nlinarith only [h1]
    nlinarith only [hM,h2]
  · calc
      _≤C*(Q*W)*(V-U+1):=hscale
      _≤C*(4*(2^e)^2)*(V-U+1):=Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hQW.le)
      _=_:=by ring

/-- A single log-log shell start works for every quotient below T.
A dyadic exponent avoids numerical rounding or real logarithms. -/
theorem rough_shell_start (T n:ℕ) (hT:T≤2^n):
    ∃ z:ℕ,16≤z∧16*Nat.log 2 T≤2^z∧
      z≤16+Nat.clog 2 (16*n) := by
  let z:=16+Nat.clog 2 (16*n)
  have hlog:Nat.log 2 T≤n:=by
    have h:=Nat.log_mono_right (b:=2) hT
    simpa [Nat.log_pow (by decide:1<2)] using h
  have hcl:16*n≤2^(Nat.clog 2 (16*n)):=Nat.le_pow_clog (by decide) _
  have hz:2^(Nat.clog 2 (16*n))≤2^z:=Nat.pow_le_pow_right (by decide) (by dsimp [z];omega)
  exact ⟨z,by dsimp [z];omega,(Nat.mul_le_mul_left _ hlog).trans (hcl.trans hz),le_rfl⟩
#print axioms rough_window_physical_transfer
#print axioms rough_shell_start
end Erdos287

namespace Erdos287
/-- Uniform logarithmic sieve scale: polynomially many multipliers
in n suffice for a cofactor bound L*n^a and quotient T<=2^n.
The log-log shell start is absorbed by a growing binary log n. -/
theorem rough_ordinary_scale (n L a D X K T:ℕ)
    (hn:2≤n) (hL:L≤n) (hT:T≤2^n) (hK0:0<K)
    (hK:K≤L*n^a)
    (hX:n^(a+2+8*(648*D*(a+3)+44))≤X):
    ∃ k z b:ℕ,16≤z∧2*z≤k∧16*Nat.log 2 T≤2^z∧32≤k∧
      2^(8*k)≤X/K+1∧K≤2^b∧K≤X∧324*D*(b+2)≤k := by
  let r:=Nat.log 2 n
  have hr:0<r:=Nat.le_log_of_pow_le (by decide:1<2) (show 2^1≤n by simpa using hn)
  have hlow:2^r≤n:=Nat.pow_log_le_self 2 (by omega)
  have hhi:n<2^(r+1):=Nat.lt_pow_succ_log_self (by decide) _
  let b:=(a+1)*(r+1)
  let k:=(648*D*(a+3)+44)*r
  obtain ⟨z,hz,hzc,hzle⟩:=rough_shell_start T n hT
  have hz':z≤r+21:=by
    have hp:16*n≤2^(r+5):=by
      have h:=Nat.mul_le_mul_left 16 hhi.le
      rwa [show 2^(r+5)=16*2^(r+1) by rw [show r+5=4+(r+1) by omega,pow_add];norm_num] 
    have hcl:Nat.clog 2 (16*n)≤r+5:=(Nat.clog_le_iff_le_pow (by decide:1<2)).mpr hp
    omega
  have hk:2*z≤k:=by
    have h44:44*r≤k:=by dsimp [k];exact Nat.mul_le_mul_right _ (by omega)
    nlinarith only [hz',h44,hr]
  have hk32:32≤k:=by omega
  have hK':K≤2^b:=by
    calc
      _≤n*n^a:=hK.trans (Nat.mul_le_mul_right _ hL)
      _≤2^(r+1)*(2^(r+1))^a:=Nat.mul_le_mul hhi.le (Nat.pow_le_pow_left hhi.le _)
      _=2^b:=by dsimp [b];rw [←pow_mul,←pow_add];congr 1;ring
  have hmar:324*D*(b+2)≤k:=by
    have hb:b+2≤2*(a+3)*r:=by dsimp [b];nlinarith only [hr,Nat.mul_le_mul_left (a+1) hr]
    have hh:=Nat.mul_le_mul_left (324*D) hb
    dsimp [k]
    nlinarith only [hh]
  have hKT:K≤X:=by
    calc
      _≤n^(a+1):=by rw [pow_succ'];exact hK.trans (Nat.mul_le_mul_right _ hL)
      _≤_:= (Nat.pow_le_pow_right (by omega) (by omega)).trans hX
  have hlen:2^(8*k)≤X/K+1:=by
    have hpow:2^(8*k)≤n^(8*(648*D*(a+3)+44)):=by
      calc
        _=(2^r)^(8*(648*D*(a+3)+44)):=by rw [←pow_mul];congr 1;dsimp [k];ring
        _≤_:=Nat.pow_le_pow_left hlow _
    have hprod:K*2^(8*k)≤X:=by
      calc
        _≤n^(a+1)*n^(8*(648*D*(a+3)+44)):=Nat.mul_le_mul (by rw [pow_succ'];exact hK.trans (Nat.mul_le_mul_right _ hL)) hpow
        _=n^(a+1+8*(648*D*(a+3)+44)):=by rw [pow_add n (a+1)]
        _≤_:= (Nat.pow_le_pow_right (by omega) (by omega)).trans hX
    exact ((Nat.le_div_iff_mul_le hK0).mpr (by simpa [mul_comm] using hprod)).trans (Nat.le_succ _)
  exact ⟨k,z,b,hz,hk,hzc,hk32,hlen,hK',hKT,hmar⟩
#print axioms rough_ordinary_scale
end Erdos287

namespace Erdos287
/-- Explicit polynomial conditions discharge both proper-power
contact inequalities. All occurrences of log M are bounded by n. -/
theorem rough_power_scale (M K n X C C' D L a:ℕ)
    (hn:1≤n) (hK:K≤L*n^a) (hlog:Nat.log 2 M≤n)
    (hX:(256*C'*D^2*L^2+16*D*L+16*C*D*L)*n^(2*a+4) + 16*D*L*n^(a+3)≤X)
    (hM:16*C*D*L*n^(a+3)≤M.sqrt):
    let B:=(2*K*(Nat.log 2 M))*(2*(Nat.log 2 M)*(Nat.log 2 M))
    let B':=(2*K*(Nat.log 2 M))*(2*(Nat.log 2 M))
    2*(2*D)*B≤X ∧ 2*C*(2*D)*B≤M.sqrt ∧
      4*C'*((2*D)*B')^2≤X ∧ 2*(2*D)*B'≤X := by
  let l:=Nat.log 2 M
  let B:=(2*K*l)*(2*l*l)
  let B':=(2*K*l)*(2*l)
  have hb:B≤4*L*n^(a+3):=by
    calc
      _=4*K*l^3:=by dsimp [B];ring
      _≤4*(L*n^a)*n^3:=Nat.mul_le_mul (Nat.mul_le_mul_left _ hK) (Nat.pow_le_pow_left hlog _)
      _=_:=by rw [pow_add];ring
  have hb':B'≤4*L*n^(a+2):=by
    calc
      _=4*K*l^2:=by dsimp [B'];ring
      _≤4*(L*n^a)*n^2:=Nat.mul_le_mul (Nat.mul_le_mul_left _ hK) (Nat.pow_le_pow_left hlog _)
      _=_:=by rw [pow_add];ring
  have h1:2*(2*D)*B≤16*D*L*n^(a+3):=by nlinarith only [Nat.mul_le_mul_left (4*D) hb]
  have h2:2*C*(2*D)*B≤16*C*D*L*n^(a+3):=by nlinarith only [Nat.mul_le_mul_left (4*C*D) hb]

  have h3:4*C'*((2*D)*B')^2≤256*C'*D^2*L^2*n^(2*a+4):=by
    have hh:=Nat.pow_le_pow_left (Nat.mul_le_mul_left (2*D) hb') 2
    have hh':4*C'*((2*D)*B')^2≤4*C'*(2*D*(4*L*n^(a+2)))^2:=Nat.mul_le_mul_left _ hh
    calc
      _≤_:=hh'
      _=_:=by rw [mul_pow,mul_pow,mul_pow,←pow_mul];ring_nf <;> congr 1 <;> ring
  have h4:2*(2*D)*B'≤16*D*L*n^(a+2):=by nlinarith only [Nat.mul_le_mul_left (4*D) hb']
  have hexp:n^(a+2)≤n^(2*a+4):=Nat.pow_le_pow_right hn (by omega)
  have h4':2*(2*D)*B'≤16*D*L*n^(2*a+4):=h4.trans (Nat.mul_le_mul_left _ hexp)
  change 2*(2*D)*B≤X∧2*C*(2*D)*B≤M.sqrt∧4*C'*((2*D)*B')^2≤X∧2*(2*D)*B'≤X
  refine ⟨h1.trans ?_,h2.trans hM,h3.trans ?_,h4'.trans ?_⟩
  · exact (Nat.le_add_left _ _).trans hX
  · have hh:256*C'*D^2*L^2≤256*C'*D^2*L^2+16*D*L+16*C*D*L:=by omega
    exact (Nat.mul_le_mul_right _ hh).trans ((Nat.le_add_right _ _).trans hX)
  · have hh:16*D*L≤256*C'*D^2*L^2+16*D*L+16*C*D*L:=by omega
    exact (Nat.mul_le_mul_right _ hh).trans ((Nat.le_add_right _ _).trans hX)
#print axioms rough_power_scale
end Erdos287

namespace Erdos287
/-- Leave room for the upper partner, not just its active column.
For W>=16, we can place every active column and its rough partner
in the original interval while retaining a fixed relative width. -/
theorem rough_physical_interval (M Q W a:ℕ)
    (hQ:0<Q) (hW:16≤W) (hB:1000≤M/(Q*W)) (ha:5*a≤2*M):
    ∃ U V:ℕ,0<U∧U<V∧V≤40*(V-U)∧
      M≤80*(Q*W)*(V-U+1)∧a<Q*W*U∧(2*W+1)*Q*V≤M∧
      M/(Q*W)≤40*(V-U+1) := by
  let A:=Q*W
  let B:=M/A
  let U:=2*B/5+2
  let V:=9*B/20
  have hB':1000≤B:=hB
  have hA:0<A:=mul_pos hQ (by omega)
  have hM1:A*B≤M:=Nat.mul_div_le _ _
  have hM2:M<A*(B+1):=by
    have h:=Nat.mod_lt M hA
    have he:=Nat.div_add_mod M A
    dsimp [B]
    rw [Nat.mul_add,Nat.mul_one]
    omega
  have hu:2*B+2≤5*U:=by dsimp [U];omega
  have hV:20*V≤9*B:=by dsimp [V];omega
  have hUV:U<V:=by dsimp [U,V];omega
  have hwidth:B≤40*(V-U+1):=by dsimp [U,V];omega
  have hwidth2:B+1≤80*(V-U+1):=by omega
  have haU:a<A*U:=by
    have h1:=Nat.mul_le_mul_left A hu
    have h2:=Nat.mul_lt_mul_of_pos_left hM2 (by decide:0<2)
    nlinarith only [h1,h2,ha]
  have hWV:(2*W+1)*V≤W*B:=by
    have h1:=Nat.mul_le_mul_left (2*W+1) hV
    have h2:9*(2*W+1)≤20*W:=by omega
    have h3:=Nat.mul_le_mul_right B h2
    nlinarith only [h1,h3]
  have hVM:(2*W+1)*Q*V≤M:=by
    have h1:=Nat.mul_le_mul_left Q hWV
    dsimp [A] at hM1
    nlinarith only [hM1,h1]
  refine ⟨U,V,by dsimp [U];omega,hUV,by dsimp [U,V];omega,?_,haU,hVM,hwidth⟩
  have hh:=Nat.mul_le_mul_left A hwidth2
  dsimp [A] at hM2 hh ⊢
  nlinarith only [hh,hM2]
#print axioms rough_physical_interval
end Erdos287
