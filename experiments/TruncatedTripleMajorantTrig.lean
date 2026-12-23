module
public import TruncatedTripleMajorant
public import CosPolynomialTransfer
@[expose] public section
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem truncated_triple_trig_majorant (x : ℝ) : |(6613/20000:ℝ)*Real.cos (1*x) + (9471/50000:ℝ)*Real.cos (5*x) + (4003/12500:ℝ)*Real.cos (7*x) + (15969/100000:ℝ)*Real.cos (13*x)| ≤ (224807/781250:ℝ) + (7803189/100000000:ℝ)*Real.cos (2*x) + (999/1000000:ℝ)*Real.cos (4*x) + (6512481/20000000:ℝ)*Real.cos (6*x) + (468531/3125000:ℝ)*Real.cos (8*x) + (966033/10000000:ℝ)*Real.cos (12*x) + (6020973/100000000:ℝ)*Real.cos (14*x) + (16983/20000000:ℝ)*Real.cos (20*x) := by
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
  have hp13 : Real.cos (13*x)=(13/1:ℝ)*(Real.cos x)^1+(-364/1:ℝ)*(Real.cos x)^3+(2912/1:ℝ)*(Real.cos x)^5+(-9984/1:ℝ)*(Real.cos x)^7+(16640/1:ℝ)*(Real.cos x)^9+(-13312/1:ℝ)*(Real.cos x)^11+(4096/1:ℝ)*(Real.cos x)^13 := by 
    have hrec := Real.two_mul_cos_mul_cos x (12*x)
    rw [show x-(12:ℝ)*x = -(11*x) by ring, Real.cos_neg, show x+(12:ℝ)*x=13*x by ring,hp12,hp11] at hrec
    calc _ = 2*Real.cos x*((1/1:ℝ)*(Real.cos x)^0+(-72/1:ℝ)*(Real.cos x)^2+(840/1:ℝ)*(Real.cos x)^4+(-3584/1:ℝ)*(Real.cos x)^6+(6912/1:ℝ)*(Real.cos x)^8+(-6144/1:ℝ)*(Real.cos x)^10+(2048/1:ℝ)*(Real.cos x)^12)-((-11/1:ℝ)*(Real.cos x)^1+(220/1:ℝ)*(Real.cos x)^3+(-1232/1:ℝ)*(Real.cos x)^5+(2816/1:ℝ)*(Real.cos x)^7+(-2816/1:ℝ)*(Real.cos x)^9+(1024/1:ℝ)*(Real.cos x)^11) := by linarith only [hrec]
      _ = _ := by ring
  have hp14 : Real.cos (14*x)=(-1/1:ℝ)*(Real.cos x)^0+(98/1:ℝ)*(Real.cos x)^2+(-1568/1:ℝ)*(Real.cos x)^4+(9408/1:ℝ)*(Real.cos x)^6+(-26880/1:ℝ)*(Real.cos x)^8+(39424/1:ℝ)*(Real.cos x)^10+(-28672/1:ℝ)*(Real.cos x)^12+(8192/1:ℝ)*(Real.cos x)^14 := by 
    have hrec := Real.two_mul_cos_mul_cos x (13*x)
    rw [show x-(13:ℝ)*x = -(12*x) by ring, Real.cos_neg, show x+(13:ℝ)*x=14*x by ring,hp13,hp12] at hrec
    calc _ = 2*Real.cos x*((13/1:ℝ)*(Real.cos x)^1+(-364/1:ℝ)*(Real.cos x)^3+(2912/1:ℝ)*(Real.cos x)^5+(-9984/1:ℝ)*(Real.cos x)^7+(16640/1:ℝ)*(Real.cos x)^9+(-13312/1:ℝ)*(Real.cos x)^11+(4096/1:ℝ)*(Real.cos x)^13)-((1/1:ℝ)*(Real.cos x)^0+(-72/1:ℝ)*(Real.cos x)^2+(840/1:ℝ)*(Real.cos x)^4+(-3584/1:ℝ)*(Real.cos x)^6+(6912/1:ℝ)*(Real.cos x)^8+(-6144/1:ℝ)*(Real.cos x)^10+(2048/1:ℝ)*(Real.cos x)^12) := by linarith only [hrec]
      _ = _ := by ring
  have hp15 : Real.cos (15*x)=(-15/1:ℝ)*(Real.cos x)^1+(560/1:ℝ)*(Real.cos x)^3+(-6048/1:ℝ)*(Real.cos x)^5+(28800/1:ℝ)*(Real.cos x)^7+(-70400/1:ℝ)*(Real.cos x)^9+(92160/1:ℝ)*(Real.cos x)^11+(-61440/1:ℝ)*(Real.cos x)^13+(16384/1:ℝ)*(Real.cos x)^15 := by 
    have hrec := Real.two_mul_cos_mul_cos x (14*x)
    rw [show x-(14:ℝ)*x = -(13*x) by ring, Real.cos_neg, show x+(14:ℝ)*x=15*x by ring,hp14,hp13] at hrec
    calc _ = 2*Real.cos x*((-1/1:ℝ)*(Real.cos x)^0+(98/1:ℝ)*(Real.cos x)^2+(-1568/1:ℝ)*(Real.cos x)^4+(9408/1:ℝ)*(Real.cos x)^6+(-26880/1:ℝ)*(Real.cos x)^8+(39424/1:ℝ)*(Real.cos x)^10+(-28672/1:ℝ)*(Real.cos x)^12+(8192/1:ℝ)*(Real.cos x)^14)-((13/1:ℝ)*(Real.cos x)^1+(-364/1:ℝ)*(Real.cos x)^3+(2912/1:ℝ)*(Real.cos x)^5+(-9984/1:ℝ)*(Real.cos x)^7+(16640/1:ℝ)*(Real.cos x)^9+(-13312/1:ℝ)*(Real.cos x)^11+(4096/1:ℝ)*(Real.cos x)^13) := by linarith only [hrec]
      _ = _ := by ring
  have hp16 : Real.cos (16*x)=(1/1:ℝ)*(Real.cos x)^0+(-128/1:ℝ)*(Real.cos x)^2+(2688/1:ℝ)*(Real.cos x)^4+(-21504/1:ℝ)*(Real.cos x)^6+(84480/1:ℝ)*(Real.cos x)^8+(-180224/1:ℝ)*(Real.cos x)^10+(212992/1:ℝ)*(Real.cos x)^12+(-131072/1:ℝ)*(Real.cos x)^14+(32768/1:ℝ)*(Real.cos x)^16 := by 
    have hrec := Real.two_mul_cos_mul_cos x (15*x)
    rw [show x-(15:ℝ)*x = -(14*x) by ring, Real.cos_neg, show x+(15:ℝ)*x=16*x by ring,hp15,hp14] at hrec
    calc _ = 2*Real.cos x*((-15/1:ℝ)*(Real.cos x)^1+(560/1:ℝ)*(Real.cos x)^3+(-6048/1:ℝ)*(Real.cos x)^5+(28800/1:ℝ)*(Real.cos x)^7+(-70400/1:ℝ)*(Real.cos x)^9+(92160/1:ℝ)*(Real.cos x)^11+(-61440/1:ℝ)*(Real.cos x)^13+(16384/1:ℝ)*(Real.cos x)^15)-((-1/1:ℝ)*(Real.cos x)^0+(98/1:ℝ)*(Real.cos x)^2+(-1568/1:ℝ)*(Real.cos x)^4+(9408/1:ℝ)*(Real.cos x)^6+(-26880/1:ℝ)*(Real.cos x)^8+(39424/1:ℝ)*(Real.cos x)^10+(-28672/1:ℝ)*(Real.cos x)^12+(8192/1:ℝ)*(Real.cos x)^14) := by linarith only [hrec]
      _ = _ := by ring
  have hp17 : Real.cos (17*x)=(17/1:ℝ)*(Real.cos x)^1+(-816/1:ℝ)*(Real.cos x)^3+(11424/1:ℝ)*(Real.cos x)^5+(-71808/1:ℝ)*(Real.cos x)^7+(239360/1:ℝ)*(Real.cos x)^9+(-452608/1:ℝ)*(Real.cos x)^11+(487424/1:ℝ)*(Real.cos x)^13+(-278528/1:ℝ)*(Real.cos x)^15+(65536/1:ℝ)*(Real.cos x)^17 := by 
    have hrec := Real.two_mul_cos_mul_cos x (16*x)
    rw [show x-(16:ℝ)*x = -(15*x) by ring, Real.cos_neg, show x+(16:ℝ)*x=17*x by ring,hp16,hp15] at hrec
    calc _ = 2*Real.cos x*((1/1:ℝ)*(Real.cos x)^0+(-128/1:ℝ)*(Real.cos x)^2+(2688/1:ℝ)*(Real.cos x)^4+(-21504/1:ℝ)*(Real.cos x)^6+(84480/1:ℝ)*(Real.cos x)^8+(-180224/1:ℝ)*(Real.cos x)^10+(212992/1:ℝ)*(Real.cos x)^12+(-131072/1:ℝ)*(Real.cos x)^14+(32768/1:ℝ)*(Real.cos x)^16)-((-15/1:ℝ)*(Real.cos x)^1+(560/1:ℝ)*(Real.cos x)^3+(-6048/1:ℝ)*(Real.cos x)^5+(28800/1:ℝ)*(Real.cos x)^7+(-70400/1:ℝ)*(Real.cos x)^9+(92160/1:ℝ)*(Real.cos x)^11+(-61440/1:ℝ)*(Real.cos x)^13+(16384/1:ℝ)*(Real.cos x)^15) := by linarith only [hrec]
      _ = _ := by ring
  have hp18 : Real.cos (18*x)=(-1/1:ℝ)*(Real.cos x)^0+(162/1:ℝ)*(Real.cos x)^2+(-4320/1:ℝ)*(Real.cos x)^4+(44352/1:ℝ)*(Real.cos x)^6+(-228096/1:ℝ)*(Real.cos x)^8+(658944/1:ℝ)*(Real.cos x)^10+(-1118208/1:ℝ)*(Real.cos x)^12+(1105920/1:ℝ)*(Real.cos x)^14+(-589824/1:ℝ)*(Real.cos x)^16+(131072/1:ℝ)*(Real.cos x)^18 := by 
    have hrec := Real.two_mul_cos_mul_cos x (17*x)
    rw [show x-(17:ℝ)*x = -(16*x) by ring, Real.cos_neg, show x+(17:ℝ)*x=18*x by ring,hp17,hp16] at hrec
    calc _ = 2*Real.cos x*((17/1:ℝ)*(Real.cos x)^1+(-816/1:ℝ)*(Real.cos x)^3+(11424/1:ℝ)*(Real.cos x)^5+(-71808/1:ℝ)*(Real.cos x)^7+(239360/1:ℝ)*(Real.cos x)^9+(-452608/1:ℝ)*(Real.cos x)^11+(487424/1:ℝ)*(Real.cos x)^13+(-278528/1:ℝ)*(Real.cos x)^15+(65536/1:ℝ)*(Real.cos x)^17)-((1/1:ℝ)*(Real.cos x)^0+(-128/1:ℝ)*(Real.cos x)^2+(2688/1:ℝ)*(Real.cos x)^4+(-21504/1:ℝ)*(Real.cos x)^6+(84480/1:ℝ)*(Real.cos x)^8+(-180224/1:ℝ)*(Real.cos x)^10+(212992/1:ℝ)*(Real.cos x)^12+(-131072/1:ℝ)*(Real.cos x)^14+(32768/1:ℝ)*(Real.cos x)^16) := by linarith only [hrec]
      _ = _ := by ring
  have hp19 : Real.cos (19*x)=(-19/1:ℝ)*(Real.cos x)^1+(1140/1:ℝ)*(Real.cos x)^3+(-20064/1:ℝ)*(Real.cos x)^5+(160512/1:ℝ)*(Real.cos x)^7+(-695552/1:ℝ)*(Real.cos x)^9+(1770496/1:ℝ)*(Real.cos x)^11+(-2723840/1:ℝ)*(Real.cos x)^13+(2490368/1:ℝ)*(Real.cos x)^15+(-1245184/1:ℝ)*(Real.cos x)^17+(262144/1:ℝ)*(Real.cos x)^19 := by 
    have hrec := Real.two_mul_cos_mul_cos x (18*x)
    rw [show x-(18:ℝ)*x = -(17*x) by ring, Real.cos_neg, show x+(18:ℝ)*x=19*x by ring,hp18,hp17] at hrec
    calc _ = 2*Real.cos x*((-1/1:ℝ)*(Real.cos x)^0+(162/1:ℝ)*(Real.cos x)^2+(-4320/1:ℝ)*(Real.cos x)^4+(44352/1:ℝ)*(Real.cos x)^6+(-228096/1:ℝ)*(Real.cos x)^8+(658944/1:ℝ)*(Real.cos x)^10+(-1118208/1:ℝ)*(Real.cos x)^12+(1105920/1:ℝ)*(Real.cos x)^14+(-589824/1:ℝ)*(Real.cos x)^16+(131072/1:ℝ)*(Real.cos x)^18)-((17/1:ℝ)*(Real.cos x)^1+(-816/1:ℝ)*(Real.cos x)^3+(11424/1:ℝ)*(Real.cos x)^5+(-71808/1:ℝ)*(Real.cos x)^7+(239360/1:ℝ)*(Real.cos x)^9+(-452608/1:ℝ)*(Real.cos x)^11+(487424/1:ℝ)*(Real.cos x)^13+(-278528/1:ℝ)*(Real.cos x)^15+(65536/1:ℝ)*(Real.cos x)^17) := by linarith only [hrec]
      _ = _ := by ring
  have hp20 : Real.cos (20*x)=(1/1:ℝ)*(Real.cos x)^0+(-200/1:ℝ)*(Real.cos x)^2+(6600/1:ℝ)*(Real.cos x)^4+(-84480/1:ℝ)*(Real.cos x)^6+(549120/1:ℝ)*(Real.cos x)^8+(-2050048/1:ℝ)*(Real.cos x)^10+(4659200/1:ℝ)*(Real.cos x)^12+(-6553600/1:ℝ)*(Real.cos x)^14+(5570560/1:ℝ)*(Real.cos x)^16+(-2621440/1:ℝ)*(Real.cos x)^18+(524288/1:ℝ)*(Real.cos x)^20 := by 
    have hrec := Real.two_mul_cos_mul_cos x (19*x)
    rw [show x-(19:ℝ)*x = -(18*x) by ring, Real.cos_neg, show x+(19:ℝ)*x=20*x by ring,hp19,hp18] at hrec
    calc _ = 2*Real.cos x*((-19/1:ℝ)*(Real.cos x)^1+(1140/1:ℝ)*(Real.cos x)^3+(-20064/1:ℝ)*(Real.cos x)^5+(160512/1:ℝ)*(Real.cos x)^7+(-695552/1:ℝ)*(Real.cos x)^9+(1770496/1:ℝ)*(Real.cos x)^11+(-2723840/1:ℝ)*(Real.cos x)^13+(2490368/1:ℝ)*(Real.cos x)^15+(-1245184/1:ℝ)*(Real.cos x)^17+(262144/1:ℝ)*(Real.cos x)^19)-((-1/1:ℝ)*(Real.cos x)^0+(162/1:ℝ)*(Real.cos x)^2+(-4320/1:ℝ)*(Real.cos x)^4+(44352/1:ℝ)*(Real.cos x)^6+(-228096/1:ℝ)*(Real.cos x)^8+(658944/1:ℝ)*(Real.cos x)^10+(-1118208/1:ℝ)*(Real.cos x)^12+(1105920/1:ℝ)*(Real.cos x)^14+(-589824/1:ℝ)*(Real.cos x)^16+(131072/1:ℝ)*(Real.cos x)^18) := by linarith only [hrec]
      _ = _ := by ring
  rw [hp1,hp2,hp4,hp5,hp6,hp7,hp8,hp12,hp13,hp14,hp20]
  have h := trunc_triple_majorant (Real.cos x) (Real.neg_one_le_cos x) (Real.cos_le_one x)
  unfold truncTripleF truncTripleG at h
  convert h using 1 <;> ring
#print axioms truncated_triple_trig_majorant
end Erdos287
