module
public import QuadMajorant
public import CosPolynomialTransfer
@[expose] public section
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem quad_trig_majorant (x : ℝ) : |(23137/100000:ℝ)*Real.cos (1*x) + (933/4000:ℝ)*Real.cos (3*x) + (3747/20000:ℝ)*Real.cos (5*x) + (14111/100000:ℝ)*Real.cos (7*x) + (1893/20000:ℝ)*Real.cos (9*x) + (7911/100000:ℝ)*Real.cos (11*x) + (829/25000:ℝ)*Real.cos (15*x)| ≤ (192059/1250000:ℝ) + (19751229/100000000:ℝ)*Real.cos (2*x) + (4284711/20000000:ℝ)*Real.cos (4*x) + (8334657/50000000:ℝ)*Real.cos (6*x) + (2386611/20000000:ℝ)*Real.cos (8*x) + (1449549/20000000:ℝ)*Real.cos (10*x) + (308691/6250000:ℝ)*Real.cos (12*x) + (2434563/100000000:ℝ)*Real.cos (14*x) + (236763/100000000:ℝ)*Real.cos (26*x) := by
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
  have hp21 : Real.cos (21*x)=(21/1:ℝ)*(Real.cos x)^1+(-1540/1:ℝ)*(Real.cos x)^3+(33264/1:ℝ)*(Real.cos x)^5+(-329472/1:ℝ)*(Real.cos x)^7+(1793792/1:ℝ)*(Real.cos x)^9+(-5870592/1:ℝ)*(Real.cos x)^11+(12042240/1:ℝ)*(Real.cos x)^13+(-15597568/1:ℝ)*(Real.cos x)^15+(12386304/1:ℝ)*(Real.cos x)^17+(-5505024/1:ℝ)*(Real.cos x)^19+(1048576/1:ℝ)*(Real.cos x)^21 := by 
    have hrec := Real.two_mul_cos_mul_cos x (20*x)
    rw [show x-(20:ℝ)*x = -(19*x) by ring, Real.cos_neg, show x+(20:ℝ)*x=21*x by ring,hp20,hp19] at hrec
    calc _ = 2*Real.cos x*((1/1:ℝ)*(Real.cos x)^0+(-200/1:ℝ)*(Real.cos x)^2+(6600/1:ℝ)*(Real.cos x)^4+(-84480/1:ℝ)*(Real.cos x)^6+(549120/1:ℝ)*(Real.cos x)^8+(-2050048/1:ℝ)*(Real.cos x)^10+(4659200/1:ℝ)*(Real.cos x)^12+(-6553600/1:ℝ)*(Real.cos x)^14+(5570560/1:ℝ)*(Real.cos x)^16+(-2621440/1:ℝ)*(Real.cos x)^18+(524288/1:ℝ)*(Real.cos x)^20)-((-19/1:ℝ)*(Real.cos x)^1+(1140/1:ℝ)*(Real.cos x)^3+(-20064/1:ℝ)*(Real.cos x)^5+(160512/1:ℝ)*(Real.cos x)^7+(-695552/1:ℝ)*(Real.cos x)^9+(1770496/1:ℝ)*(Real.cos x)^11+(-2723840/1:ℝ)*(Real.cos x)^13+(2490368/1:ℝ)*(Real.cos x)^15+(-1245184/1:ℝ)*(Real.cos x)^17+(262144/1:ℝ)*(Real.cos x)^19) := by linarith only [hrec]
      _ = _ := by ring
  have hp22 : Real.cos (22*x)=(-1/1:ℝ)*(Real.cos x)^0+(242/1:ℝ)*(Real.cos x)^2+(-9680/1:ℝ)*(Real.cos x)^4+(151008/1:ℝ)*(Real.cos x)^6+(-1208064/1:ℝ)*(Real.cos x)^8+(5637632/1:ℝ)*(Real.cos x)^10+(-16400384/1:ℝ)*(Real.cos x)^12+(30638080/1:ℝ)*(Real.cos x)^14+(-36765696/1:ℝ)*(Real.cos x)^16+(27394048/1:ℝ)*(Real.cos x)^18+(-11534336/1:ℝ)*(Real.cos x)^20+(2097152/1:ℝ)*(Real.cos x)^22 := by 
    have hrec := Real.two_mul_cos_mul_cos x (21*x)
    rw [show x-(21:ℝ)*x = -(20*x) by ring, Real.cos_neg, show x+(21:ℝ)*x=22*x by ring,hp21,hp20] at hrec
    calc _ = 2*Real.cos x*((21/1:ℝ)*(Real.cos x)^1+(-1540/1:ℝ)*(Real.cos x)^3+(33264/1:ℝ)*(Real.cos x)^5+(-329472/1:ℝ)*(Real.cos x)^7+(1793792/1:ℝ)*(Real.cos x)^9+(-5870592/1:ℝ)*(Real.cos x)^11+(12042240/1:ℝ)*(Real.cos x)^13+(-15597568/1:ℝ)*(Real.cos x)^15+(12386304/1:ℝ)*(Real.cos x)^17+(-5505024/1:ℝ)*(Real.cos x)^19+(1048576/1:ℝ)*(Real.cos x)^21)-((1/1:ℝ)*(Real.cos x)^0+(-200/1:ℝ)*(Real.cos x)^2+(6600/1:ℝ)*(Real.cos x)^4+(-84480/1:ℝ)*(Real.cos x)^6+(549120/1:ℝ)*(Real.cos x)^8+(-2050048/1:ℝ)*(Real.cos x)^10+(4659200/1:ℝ)*(Real.cos x)^12+(-6553600/1:ℝ)*(Real.cos x)^14+(5570560/1:ℝ)*(Real.cos x)^16+(-2621440/1:ℝ)*(Real.cos x)^18+(524288/1:ℝ)*(Real.cos x)^20) := by linarith only [hrec]
      _ = _ := by ring
  have hp23 : Real.cos (23*x)=(-23/1:ℝ)*(Real.cos x)^1+(2024/1:ℝ)*(Real.cos x)^3+(-52624/1:ℝ)*(Real.cos x)^5+(631488/1:ℝ)*(Real.cos x)^7+(-4209920/1:ℝ)*(Real.cos x)^9+(17145856/1:ℝ)*(Real.cos x)^11+(-44843008/1:ℝ)*(Real.cos x)^13+(76873728/1:ℝ)*(Real.cos x)^15+(-85917696/1:ℝ)*(Real.cos x)^17+(60293120/1:ℝ)*(Real.cos x)^19+(-24117248/1:ℝ)*(Real.cos x)^21+(4194304/1:ℝ)*(Real.cos x)^23 := by 
    have hrec := Real.two_mul_cos_mul_cos x (22*x)
    rw [show x-(22:ℝ)*x = -(21*x) by ring, Real.cos_neg, show x+(22:ℝ)*x=23*x by ring,hp22,hp21] at hrec
    calc _ = 2*Real.cos x*((-1/1:ℝ)*(Real.cos x)^0+(242/1:ℝ)*(Real.cos x)^2+(-9680/1:ℝ)*(Real.cos x)^4+(151008/1:ℝ)*(Real.cos x)^6+(-1208064/1:ℝ)*(Real.cos x)^8+(5637632/1:ℝ)*(Real.cos x)^10+(-16400384/1:ℝ)*(Real.cos x)^12+(30638080/1:ℝ)*(Real.cos x)^14+(-36765696/1:ℝ)*(Real.cos x)^16+(27394048/1:ℝ)*(Real.cos x)^18+(-11534336/1:ℝ)*(Real.cos x)^20+(2097152/1:ℝ)*(Real.cos x)^22)-((21/1:ℝ)*(Real.cos x)^1+(-1540/1:ℝ)*(Real.cos x)^3+(33264/1:ℝ)*(Real.cos x)^5+(-329472/1:ℝ)*(Real.cos x)^7+(1793792/1:ℝ)*(Real.cos x)^9+(-5870592/1:ℝ)*(Real.cos x)^11+(12042240/1:ℝ)*(Real.cos x)^13+(-15597568/1:ℝ)*(Real.cos x)^15+(12386304/1:ℝ)*(Real.cos x)^17+(-5505024/1:ℝ)*(Real.cos x)^19+(1048576/1:ℝ)*(Real.cos x)^21) := by linarith only [hrec]
      _ = _ := by ring
  have hp24 : Real.cos (24*x)=(1/1:ℝ)*(Real.cos x)^0+(-288/1:ℝ)*(Real.cos x)^2+(13728/1:ℝ)*(Real.cos x)^4+(-256256/1:ℝ)*(Real.cos x)^6+(2471040/1:ℝ)*(Real.cos x)^8+(-14057472/1:ℝ)*(Real.cos x)^10+(50692096/1:ℝ)*(Real.cos x)^12+(-120324096/1:ℝ)*(Real.cos x)^14+(190513152/1:ℝ)*(Real.cos x)^16+(-199229440/1:ℝ)*(Real.cos x)^18+(132120576/1:ℝ)*(Real.cos x)^20+(-50331648/1:ℝ)*(Real.cos x)^22+(8388608/1:ℝ)*(Real.cos x)^24 := by 
    have hrec := Real.two_mul_cos_mul_cos x (23*x)
    rw [show x-(23:ℝ)*x = -(22*x) by ring, Real.cos_neg, show x+(23:ℝ)*x=24*x by ring,hp23,hp22] at hrec
    calc _ = 2*Real.cos x*((-23/1:ℝ)*(Real.cos x)^1+(2024/1:ℝ)*(Real.cos x)^3+(-52624/1:ℝ)*(Real.cos x)^5+(631488/1:ℝ)*(Real.cos x)^7+(-4209920/1:ℝ)*(Real.cos x)^9+(17145856/1:ℝ)*(Real.cos x)^11+(-44843008/1:ℝ)*(Real.cos x)^13+(76873728/1:ℝ)*(Real.cos x)^15+(-85917696/1:ℝ)*(Real.cos x)^17+(60293120/1:ℝ)*(Real.cos x)^19+(-24117248/1:ℝ)*(Real.cos x)^21+(4194304/1:ℝ)*(Real.cos x)^23)-((-1/1:ℝ)*(Real.cos x)^0+(242/1:ℝ)*(Real.cos x)^2+(-9680/1:ℝ)*(Real.cos x)^4+(151008/1:ℝ)*(Real.cos x)^6+(-1208064/1:ℝ)*(Real.cos x)^8+(5637632/1:ℝ)*(Real.cos x)^10+(-16400384/1:ℝ)*(Real.cos x)^12+(30638080/1:ℝ)*(Real.cos x)^14+(-36765696/1:ℝ)*(Real.cos x)^16+(27394048/1:ℝ)*(Real.cos x)^18+(-11534336/1:ℝ)*(Real.cos x)^20+(2097152/1:ℝ)*(Real.cos x)^22) := by linarith only [hrec]
      _ = _ := by ring
  have hp25 : Real.cos (25*x)=(25/1:ℝ)*(Real.cos x)^1+(-2600/1:ℝ)*(Real.cos x)^3+(80080/1:ℝ)*(Real.cos x)^5+(-1144000/1:ℝ)*(Real.cos x)^7+(9152000/1:ℝ)*(Real.cos x)^9+(-45260800/1:ℝ)*(Real.cos x)^11+(146227200/1:ℝ)*(Real.cos x)^13+(-317521920/1:ℝ)*(Real.cos x)^15+(466944000/1:ℝ)*(Real.cos x)^17+(-458752000/1:ℝ)*(Real.cos x)^19+(288358400/1:ℝ)*(Real.cos x)^21+(-104857600/1:ℝ)*(Real.cos x)^23+(16777216/1:ℝ)*(Real.cos x)^25 := by 
    have hrec := Real.two_mul_cos_mul_cos x (24*x)
    rw [show x-(24:ℝ)*x = -(23*x) by ring, Real.cos_neg, show x+(24:ℝ)*x=25*x by ring,hp24,hp23] at hrec
    calc _ = 2*Real.cos x*((1/1:ℝ)*(Real.cos x)^0+(-288/1:ℝ)*(Real.cos x)^2+(13728/1:ℝ)*(Real.cos x)^4+(-256256/1:ℝ)*(Real.cos x)^6+(2471040/1:ℝ)*(Real.cos x)^8+(-14057472/1:ℝ)*(Real.cos x)^10+(50692096/1:ℝ)*(Real.cos x)^12+(-120324096/1:ℝ)*(Real.cos x)^14+(190513152/1:ℝ)*(Real.cos x)^16+(-199229440/1:ℝ)*(Real.cos x)^18+(132120576/1:ℝ)*(Real.cos x)^20+(-50331648/1:ℝ)*(Real.cos x)^22+(8388608/1:ℝ)*(Real.cos x)^24)-((-23/1:ℝ)*(Real.cos x)^1+(2024/1:ℝ)*(Real.cos x)^3+(-52624/1:ℝ)*(Real.cos x)^5+(631488/1:ℝ)*(Real.cos x)^7+(-4209920/1:ℝ)*(Real.cos x)^9+(17145856/1:ℝ)*(Real.cos x)^11+(-44843008/1:ℝ)*(Real.cos x)^13+(76873728/1:ℝ)*(Real.cos x)^15+(-85917696/1:ℝ)*(Real.cos x)^17+(60293120/1:ℝ)*(Real.cos x)^19+(-24117248/1:ℝ)*(Real.cos x)^21+(4194304/1:ℝ)*(Real.cos x)^23) := by linarith only [hrec]
      _ = _ := by ring
  have hp26 : Real.cos (26*x)=(-1/1:ℝ)*(Real.cos x)^0+(338/1:ℝ)*(Real.cos x)^2+(-18928/1:ℝ)*(Real.cos x)^4+(416416/1:ℝ)*(Real.cos x)^6+(-4759040/1:ℝ)*(Real.cos x)^8+(32361472/1:ℝ)*(Real.cos x)^10+(-141213696/1:ℝ)*(Real.cos x)^12+(412778496/1:ℝ)*(Real.cos x)^14+(-825556992/1:ℝ)*(Real.cos x)^16+(1133117440/1:ℝ)*(Real.cos x)^18+(-1049624576/1:ℝ)*(Real.cos x)^20+(627048448/1:ℝ)*(Real.cos x)^22+(-218103808/1:ℝ)*(Real.cos x)^24+(33554432/1:ℝ)*(Real.cos x)^26 := by 
    have hrec := Real.two_mul_cos_mul_cos x (25*x)
    rw [show x-(25:ℝ)*x = -(24*x) by ring, Real.cos_neg, show x+(25:ℝ)*x=26*x by ring,hp25,hp24] at hrec
    calc _ = 2*Real.cos x*((25/1:ℝ)*(Real.cos x)^1+(-2600/1:ℝ)*(Real.cos x)^3+(80080/1:ℝ)*(Real.cos x)^5+(-1144000/1:ℝ)*(Real.cos x)^7+(9152000/1:ℝ)*(Real.cos x)^9+(-45260800/1:ℝ)*(Real.cos x)^11+(146227200/1:ℝ)*(Real.cos x)^13+(-317521920/1:ℝ)*(Real.cos x)^15+(466944000/1:ℝ)*(Real.cos x)^17+(-458752000/1:ℝ)*(Real.cos x)^19+(288358400/1:ℝ)*(Real.cos x)^21+(-104857600/1:ℝ)*(Real.cos x)^23+(16777216/1:ℝ)*(Real.cos x)^25)-((1/1:ℝ)*(Real.cos x)^0+(-288/1:ℝ)*(Real.cos x)^2+(13728/1:ℝ)*(Real.cos x)^4+(-256256/1:ℝ)*(Real.cos x)^6+(2471040/1:ℝ)*(Real.cos x)^8+(-14057472/1:ℝ)*(Real.cos x)^10+(50692096/1:ℝ)*(Real.cos x)^12+(-120324096/1:ℝ)*(Real.cos x)^14+(190513152/1:ℝ)*(Real.cos x)^16+(-199229440/1:ℝ)*(Real.cos x)^18+(132120576/1:ℝ)*(Real.cos x)^20+(-50331648/1:ℝ)*(Real.cos x)^22+(8388608/1:ℝ)*(Real.cos x)^24) := by linarith only [hrec]
      _ = _ := by ring
  rw [hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp14,hp15,hp26]
  have h := quad_majorant (Real.cos x) (Real.neg_one_le_cos x) (Real.cos_le_one x)
  unfold quadF quadG at h
  convert h using 1 <;> ring
#print axioms quad_trig_majorant
end Erdos287
