module
public import TripleMajorant
public import CosPolynomialTransfer
@[expose] public section
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem triple_trig_majorant (x : ℝ) : |(3477/10000:ℝ)*Real.cos (1*x) + (3287/10000:ℝ)*Real.cos (5*x) + (17/100:ℝ)*Real.cos (7*x) + (96/625:ℝ)*Real.cos (11*x)| ≤ (5571443/20000000:ℝ) + (1779219/25000000:ℝ)*Real.cos (2*x) + (15593391/100000000:ℝ)*Real.cos (4*x) + (15941043/50000000:ℝ)*Real.cos (6*x) + (9273717/100000000:ℝ)*Real.cos (10*x) + (1655343/20000000:ℝ)*Real.cos (12*x) := by
  have hp0 : Real.cos (0*x)=(1/1:ℝ)*(Real.cos x)^0 := by simp
  have hp1 : Real.cos (1*x)=(1/1:ℝ)*(Real.cos x)^1 := by simp
  have hp2 : Real.cos (2*x)=(-1/1:ℝ)*(Real.cos x)^0+(2/1:ℝ)*(Real.cos x)^2 := by 
    have hrec := Real.two_mul_cos_mul_cos x (1*x)
    rw [show x-(1:ℝ)*x = -(0*x) by ring, Real.cos_neg, show x+(1:ℝ)*x=2*x by ring,hp1,hp0] at hrec
    calc _ = 2*Real.cos x*((1/1:ℝ)*(Real.cos x)^1)-((1/1:ℝ)*(Real.cos x)^0) := by linarith only [hrec]
      _ = _ := by ring
  have hp3 : Real.cos (3*x)=(-3/1:ℝ)*(Real.cos x)^1+(4/1:ℝ)*(Real.cos x)^3 := by 
    have hrec := Real.two_mul_cos_mul_cos x (2*x)
    rw [show x-(2:ℝ)*x = -(1*x) by ring, Real.cos_neg, show x+(2:ℝ)*x=3*x by ring,hp2,hp1] at hrec
    calc _ = 2*Real.cos x*((-1/1:ℝ)*(Real.cos x)^0+(2/1:ℝ)*(Real.cos x)^2)-((1/1:ℝ)*(Real.cos x)^1) := by linarith only [hrec]
      _ = _ := by ring
  have hp4 : Real.cos (4*x)=(1/1:ℝ)*(Real.cos x)^0+(-8/1:ℝ)*(Real.cos x)^2+(8/1:ℝ)*(Real.cos x)^4 := by 
    have hrec := Real.two_mul_cos_mul_cos x (3*x)
    rw [show x-(3:ℝ)*x = -(2*x) by ring, Real.cos_neg, show x+(3:ℝ)*x=4*x by ring,hp3,hp2] at hrec
    calc _ = 2*Real.cos x*((-3/1:ℝ)*(Real.cos x)^1+(4/1:ℝ)*(Real.cos x)^3)-((-1/1:ℝ)*(Real.cos x)^0+(2/1:ℝ)*(Real.cos x)^2) := by linarith only [hrec]
      _ = _ := by ring
  have hp5 : Real.cos (5*x)=(5/1:ℝ)*(Real.cos x)^1+(-20/1:ℝ)*(Real.cos x)^3+(16/1:ℝ)*(Real.cos x)^5 := by 
    have hrec := Real.two_mul_cos_mul_cos x (4*x)
    rw [show x-(4:ℝ)*x = -(3*x) by ring, Real.cos_neg, show x+(4:ℝ)*x=5*x by ring,hp4,hp3] at hrec
    calc _ = 2*Real.cos x*((1/1:ℝ)*(Real.cos x)^0+(-8/1:ℝ)*(Real.cos x)^2+(8/1:ℝ)*(Real.cos x)^4)-((-3/1:ℝ)*(Real.cos x)^1+(4/1:ℝ)*(Real.cos x)^3) := by linarith only [hrec]
      _ = _ := by ring
  have hp6 : Real.cos (6*x)=(-1/1:ℝ)*(Real.cos x)^0+(18/1:ℝ)*(Real.cos x)^2+(-48/1:ℝ)*(Real.cos x)^4+(32/1:ℝ)*(Real.cos x)^6 := by 
    have hrec := Real.two_mul_cos_mul_cos x (5*x)
    rw [show x-(5:ℝ)*x = -(4*x) by ring, Real.cos_neg, show x+(5:ℝ)*x=6*x by ring,hp5,hp4] at hrec
    calc _ = 2*Real.cos x*((5/1:ℝ)*(Real.cos x)^1+(-20/1:ℝ)*(Real.cos x)^3+(16/1:ℝ)*(Real.cos x)^5)-((1/1:ℝ)*(Real.cos x)^0+(-8/1:ℝ)*(Real.cos x)^2+(8/1:ℝ)*(Real.cos x)^4) := by linarith only [hrec]
      _ = _ := by ring
  have hp7 : Real.cos (7*x)=(-7/1:ℝ)*(Real.cos x)^1+(56/1:ℝ)*(Real.cos x)^3+(-112/1:ℝ)*(Real.cos x)^5+(64/1:ℝ)*(Real.cos x)^7 := by 
    have hrec := Real.two_mul_cos_mul_cos x (6*x)
    rw [show x-(6:ℝ)*x = -(5*x) by ring, Real.cos_neg, show x+(6:ℝ)*x=7*x by ring,hp6,hp5] at hrec
    calc _ = 2*Real.cos x*((-1/1:ℝ)*(Real.cos x)^0+(18/1:ℝ)*(Real.cos x)^2+(-48/1:ℝ)*(Real.cos x)^4+(32/1:ℝ)*(Real.cos x)^6)-((5/1:ℝ)*(Real.cos x)^1+(-20/1:ℝ)*(Real.cos x)^3+(16/1:ℝ)*(Real.cos x)^5) := by linarith only [hrec]
      _ = _ := by ring
  have hp8 : Real.cos (8*x)=(1/1:ℝ)*(Real.cos x)^0+(-32/1:ℝ)*(Real.cos x)^2+(160/1:ℝ)*(Real.cos x)^4+(-256/1:ℝ)*(Real.cos x)^6+(128/1:ℝ)*(Real.cos x)^8 := by 
    have hrec := Real.two_mul_cos_mul_cos x (7*x)
    rw [show x-(7:ℝ)*x = -(6*x) by ring, Real.cos_neg, show x+(7:ℝ)*x=8*x by ring,hp7,hp6] at hrec
    calc _ = 2*Real.cos x*((-7/1:ℝ)*(Real.cos x)^1+(56/1:ℝ)*(Real.cos x)^3+(-112/1:ℝ)*(Real.cos x)^5+(64/1:ℝ)*(Real.cos x)^7)-((-1/1:ℝ)*(Real.cos x)^0+(18/1:ℝ)*(Real.cos x)^2+(-48/1:ℝ)*(Real.cos x)^4+(32/1:ℝ)*(Real.cos x)^6) := by linarith only [hrec]
      _ = _ := by ring
  have hp9 : Real.cos (9*x)=(9/1:ℝ)*(Real.cos x)^1+(-120/1:ℝ)*(Real.cos x)^3+(432/1:ℝ)*(Real.cos x)^5+(-576/1:ℝ)*(Real.cos x)^7+(256/1:ℝ)*(Real.cos x)^9 := by 
    have hrec := Real.two_mul_cos_mul_cos x (8*x)
    rw [show x-(8:ℝ)*x = -(7*x) by ring, Real.cos_neg, show x+(8:ℝ)*x=9*x by ring,hp8,hp7] at hrec
    calc _ = 2*Real.cos x*((1/1:ℝ)*(Real.cos x)^0+(-32/1:ℝ)*(Real.cos x)^2+(160/1:ℝ)*(Real.cos x)^4+(-256/1:ℝ)*(Real.cos x)^6+(128/1:ℝ)*(Real.cos x)^8)-((-7/1:ℝ)*(Real.cos x)^1+(56/1:ℝ)*(Real.cos x)^3+(-112/1:ℝ)*(Real.cos x)^5+(64/1:ℝ)*(Real.cos x)^7) := by linarith only [hrec]
      _ = _ := by ring
  have hp10 : Real.cos (10*x)=(-1/1:ℝ)*(Real.cos x)^0+(50/1:ℝ)*(Real.cos x)^2+(-400/1:ℝ)*(Real.cos x)^4+(1120/1:ℝ)*(Real.cos x)^6+(-1280/1:ℝ)*(Real.cos x)^8+(512/1:ℝ)*(Real.cos x)^10 := by 
    have hrec := Real.two_mul_cos_mul_cos x (9*x)
    rw [show x-(9:ℝ)*x = -(8*x) by ring, Real.cos_neg, show x+(9:ℝ)*x=10*x by ring,hp9,hp8] at hrec
    calc _ = 2*Real.cos x*((9/1:ℝ)*(Real.cos x)^1+(-120/1:ℝ)*(Real.cos x)^3+(432/1:ℝ)*(Real.cos x)^5+(-576/1:ℝ)*(Real.cos x)^7+(256/1:ℝ)*(Real.cos x)^9)-((1/1:ℝ)*(Real.cos x)^0+(-32/1:ℝ)*(Real.cos x)^2+(160/1:ℝ)*(Real.cos x)^4+(-256/1:ℝ)*(Real.cos x)^6+(128/1:ℝ)*(Real.cos x)^8) := by linarith only [hrec]
      _ = _ := by ring
  have hp11 : Real.cos (11*x)=(-11/1:ℝ)*(Real.cos x)^1+(220/1:ℝ)*(Real.cos x)^3+(-1232/1:ℝ)*(Real.cos x)^5+(2816/1:ℝ)*(Real.cos x)^7+(-2816/1:ℝ)*(Real.cos x)^9+(1024/1:ℝ)*(Real.cos x)^11 := by 
    have hrec := Real.two_mul_cos_mul_cos x (10*x)
    rw [show x-(10:ℝ)*x = -(9*x) by ring, Real.cos_neg, show x+(10:ℝ)*x=11*x by ring,hp10,hp9] at hrec
    calc _ = 2*Real.cos x*((-1/1:ℝ)*(Real.cos x)^0+(50/1:ℝ)*(Real.cos x)^2+(-400/1:ℝ)*(Real.cos x)^4+(1120/1:ℝ)*(Real.cos x)^6+(-1280/1:ℝ)*(Real.cos x)^8+(512/1:ℝ)*(Real.cos x)^10)-((9/1:ℝ)*(Real.cos x)^1+(-120/1:ℝ)*(Real.cos x)^3+(432/1:ℝ)*(Real.cos x)^5+(-576/1:ℝ)*(Real.cos x)^7+(256/1:ℝ)*(Real.cos x)^9) := by linarith only [hrec]
      _ = _ := by ring
  have hp12 : Real.cos (12*x)=(1/1:ℝ)*(Real.cos x)^0+(-72/1:ℝ)*(Real.cos x)^2+(840/1:ℝ)*(Real.cos x)^4+(-3584/1:ℝ)*(Real.cos x)^6+(6912/1:ℝ)*(Real.cos x)^8+(-6144/1:ℝ)*(Real.cos x)^10+(2048/1:ℝ)*(Real.cos x)^12 := by 
    have hrec := Real.two_mul_cos_mul_cos x (11*x)
    rw [show x-(11:ℝ)*x = -(10*x) by ring, Real.cos_neg, show x+(11:ℝ)*x=12*x by ring,hp11,hp10] at hrec
    calc _ = 2*Real.cos x*((-11/1:ℝ)*(Real.cos x)^1+(220/1:ℝ)*(Real.cos x)^3+(-1232/1:ℝ)*(Real.cos x)^5+(2816/1:ℝ)*(Real.cos x)^7+(-2816/1:ℝ)*(Real.cos x)^9+(1024/1:ℝ)*(Real.cos x)^11)-((-1/1:ℝ)*(Real.cos x)^0+(50/1:ℝ)*(Real.cos x)^2+(-400/1:ℝ)*(Real.cos x)^4+(1120/1:ℝ)*(Real.cos x)^6+(-1280/1:ℝ)*(Real.cos x)^8+(512/1:ℝ)*(Real.cos x)^10) := by linarith only [hrec]
      _ = _ := by ring
  rw [hp1,hp2,hp4,hp5,hp6,hp7,hp10,hp11,hp12]
  have h := triple_pair_majorant (Real.cos x) (Real.neg_one_le_cos x) (Real.cos_le_one x)
  unfold tripleF tripleG at h
  convert h using 1 <;> ring
#print axioms triple_trig_majorant
end Erdos287
