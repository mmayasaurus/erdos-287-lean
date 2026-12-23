module
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Basic.Real.Basic
@[expose] public section
namespace Erdos287
noncomputable def generalQ (y : ℝ) : ℝ := (2867/5000:ℝ)*y^0+(-11643/5000:ℝ)*y^1+(-2137/2500:ℝ)*y^2+(10819/1250:ℝ)*y^3+(489/625:ℝ)*y^4+(-4266/625:ℝ)*y^5
private theorem gq0 (t : ℝ) (ht : 0≤t) (h1 : t≤1) : 0≤generalQ ((-1/1:ℝ)+(1/8:ℝ)*t) := by
  have he : generalQ ((-1/1:ℝ)+(1/8:ℝ)*t) = (1/1:ℝ)*t^0*(1-t)^5 + (28089/8000:ℝ)*t^1*(1-t)^4 + (152489/32000:ℝ)*t^2*(1-t)^3 + (1988207/640000:ℝ)*t^3*(1-t)^2 + (496807/512000:ℝ)*t^4*(1-t)^1 + (241051/2048000:ℝ)*t^5*(1-t)^0 := by unfold generalQ; ring
  rw [he]
  have hnon : 0≤1-t := by linarith
  positivity
private theorem gq1 (t : ℝ) (ht : 0≤t) (h1 : t≤1) : 0≤generalQ ((-7/8:ℝ)+(1/8:ℝ)*t) := by
  have he : generalQ ((-7/8:ℝ)+(1/8:ℝ)*t) = (241051/2048000:ℝ)*t^0*(1-t)^5 + (211641/1024000:ℝ)*t^1*(1-t)^4 + (66549/1280000:ℝ)*t^2*(1-t)^3 + (1527/640000:ℝ)*t^3*(1-t)^2 + (60479/640000:ℝ)*t^4*(1-t)^1 + (17573/320000:ℝ)*t^5*(1-t)^0 := by unfold generalQ; ring
  rw [he]
  have hnon : 0≤1-t := by linarith
  positivity
private theorem gq2 (t : ℝ) (ht : 0≤t) (h1 : t≤1) : 0≤generalQ ((-3/4:ℝ)+(1/4:ℝ)*t) := by
  have he : generalQ ((-3/4:ℝ)+(1/4:ℝ)*t) = (17573/320000:ℝ)*t^0*(1-t)^5 + (50779/80000:ℝ)*t^1*(1-t)^4 + (214719/80000:ℝ)*t^2*(1-t)^3 + (85827/20000:ℝ)*t^3*(1-t)^2 + (57963/20000:ℝ)*t^4*(1-t)^1 + (7043/10000:ℝ)*t^5*(1-t)^0 := by unfold generalQ; ring
  rw [he]
  have hnon : 0≤1-t := by linarith
  positivity
private theorem gq3 (t : ℝ) (ht : 0≤t) (h1 : t≤1) : 0≤generalQ ((-1/2:ℝ)+(1/2:ℝ)*t) := by
  have he : generalQ ((-1/2:ℝ)+(1/2:ℝ)*t) = (7043/10000:ℝ)*t^0*(1-t)^5 + (23841/5000:ℝ)*t^1*(1-t)^4 + (6873/625:ℝ)*t^2*(1-t)^3 + (4071/400:ℝ)*t^3*(1-t)^2 + (40313/10000:ℝ)*t^4*(1-t)^1 + (2867/5000:ℝ)*t^5*(1-t)^0 := by unfold generalQ; ring
  rw [he]
  have hnon : 0≤1-t := by linarith
  positivity
private theorem gq4 (t : ℝ) (ht : 0≤t) (h1 : t≤1) : 0≤generalQ ((0/1:ℝ)+(1/4:ℝ)*t) := by
  have he : generalQ ((0/1:ℝ)+(1/4:ℝ)*t) = (2867/5000:ℝ)*t^0*(1-t)^5 + (45697/20000:ℝ)*t^1*(1-t)^4 + (134079/40000:ℝ)*t^2*(1-t)^3 + (35457/16000:ℝ)*t^3*(1-t)^2 + (20853/32000:ℝ)*t^4*(1-t)^1 + (889/12800:ℝ)*t^5*(1-t)^0 := by unfold generalQ; ring
  rw [he]
  have hnon : 0≤1-t := by linarith
  positivity
private theorem gq5 (t : ℝ) (ht : 0≤t) (h1 : t≤1) : 0≤generalQ ((1/4:ℝ)+(1/16:ℝ)*t) := by
  have he : generalQ ((1/4:ℝ)+(1/16:ℝ)*t) = (889/12800:ℝ)*t^0*(1-t)^5 + (69419/256000:ℝ)*t^1*(1-t)^4 + (209479/512000:ℝ)*t^2*(1-t)^3 + (3033109/10240000:ℝ)*t^3*(1-t)^2 + (8378457/81920000:ℝ)*t^4*(1-t)^1 + (4420847/327680000:ℝ)*t^5*(1-t)^0 := by unfold generalQ; ring
  rw [he]
  have hnon : 0≤1-t := by linarith
  positivity
private theorem gq6 (t : ℝ) (ht : 0≤t) (h1 : t≤1) : 0≤generalQ ((5/16:ℝ)+(1/32:ℝ)*t) := by
  have he : generalQ ((5/16:ℝ)+(1/32:ℝ)*t) = (4420847/327680000:ℝ)*t^0*(1-t)^5 + (32798877/655360000:ℝ)*t^1*(1-t)^4 + (46384891/655360000:ℝ)*t^2*(1-t)^3 + (12335081/262144000:ℝ)*t^3*(1-t)^2 + (76012747/5242880000:ℝ)*t^4*(1-t)^1 + (17463449/10485760000:ℝ)*t^5*(1-t)^0 := by unfold generalQ; ring
  rw [he]
  have hnon : 0≤1-t := by linarith
  positivity
private theorem gq7 (t : ℝ) (ht : 0≤t) (h1 : t≤1) : 0≤generalQ ((11/32:ℝ)+(1/64:ℝ)*t) := by
  have he : generalQ ((11/32:ℝ)+(1/64:ℝ)*t) = (17463449/10485760000:ℝ)*t^0*(1-t)^5 + (109926241/20971520000:ℝ)*t^1*(1-t)^4 + (120403861/20971520000:ℝ)*t^2*(1-t)^3 + (102112729/41943040000:ℝ)*t^3*(1-t)^2 + (47663469/167772160000:ℝ)*t^4*(1-t)^1 + (4895261/335544320000:ℝ)*t^5*(1-t)^0 := by unfold generalQ; ring
  rw [he]
  have hnon : 0≤1-t := by linarith
  positivity
private theorem gq8 (t : ℝ) (ht : 0≤t) (h1 : t≤1) : 0≤generalQ ((23/64:ℝ)+(1/256:ℝ)*t) := by
  have he : generalQ ((23/64:ℝ)+(1/256:ℝ)*t) = (4895261/335544320000:ℝ)*t^0*(1-t)^5 + (27054587/1342177280000:ℝ)*t^1*(1-t)^4 + (67089161/2684354560000:ℝ)*t^2*(1-t)^3 + (1073550627/10737418240000:ℝ)*t^3*(1-t)^2 + (11396061121/85899345920000:ℝ)*t^4*(1-t)^1 + (17904807887/343597383680000:ℝ)*t^5*(1-t)^0 := by unfold generalQ; ring
  rw [he]
  have hnon : 0≤1-t := by linarith
  positivity
private theorem gq9 (t : ℝ) (ht : 0≤t) (h1 : t≤1) : 0≤generalQ ((93/256:ℝ)+(1/256:ℝ)*t) := by
  have he : generalQ ((93/256:ℝ)+(1/256:ℝ)*t) = (17904807887/343597383680000:ℝ)*t^0*(1-t)^5 + (66731917193/171798691840000:ℝ)*t^1*(1-t)^4 + (48233997459/42949672960000:ℝ)*t^2*(1-t)^3 + (6698713389/4294967296000:ℝ)*t^3*(1-t)^2 + (4481357151/4294967296000:ℝ)*t^4*(1-t)^1 + (23231113/85899345920:ℝ)*t^5*(1-t)^0 := by unfold generalQ; ring
  rw [he]
  have hnon : 0≤1-t := by linarith
  positivity
private theorem gq10 (t : ℝ) (ht : 0≤t) (h1 : t≤1) : 0≤generalQ ((47/128:ℝ)+(1/128:ℝ)*t) := by
  have he : generalQ ((47/128:ℝ)+(1/128:ℝ)*t) = (23231113/85899345920:ℝ)*t^0*(1-t)^5 + (264394389/134217728000:ℝ)*t^1*(1-t)^4 + (23224893/4194304000:ℝ)*t^2*(1-t)^3 + (9826641/1310720000:ℝ)*t^3*(1-t)^2 + (32177/6553600:ℝ)*t^4*(1-t)^1 + (2561/2048000:ℝ)*t^5*(1-t)^0 := by unfold generalQ; ring
  rw [he]
  have hnon : 0≤1-t := by linarith
  positivity
private theorem gq11 (t : ℝ) (ht : 0≤t) (h1 : t≤1) : 0≤generalQ ((3/8:ℝ)+(1/8:ℝ)*t) := by
  have he : generalQ ((3/8:ℝ)+(1/8:ℝ)*t) = (2561/2048000:ℝ)*t^0*(1-t)^5 + (71/2560:ℝ)*t^1*(1-t)^4 + (122427/640000:ℝ)*t^2*(1-t)^3 + (16817/40000:ℝ)*t^3*(1-t)^2 + (14749/40000:ℝ)*t^4*(1-t)^1 + (1129/10000:ℝ)*t^5*(1-t)^0 := by unfold generalQ; ring
  rw [he]
  have hnon : 0≤1-t := by linarith
  positivity
private theorem gq12 (t : ℝ) (ht : 0≤t) (h1 : t≤1) : 0≤generalQ ((1/2:ℝ)+(1/2:ℝ)*t) := by
  have he : generalQ ((1/2:ℝ)+(1/2:ℝ)*t) = (1129/10000:ℝ)*t^0*(1-t)^5 + (3369/2500:ℝ)*t^1*(1-t)^4 + (27269/5000:ℝ)*t^2*(1-t)^3 + (85493/10000:ℝ)*t^3*(1-t)^2 + (9091/2000:ℝ)*t^4*(1-t)^1 + (1/500:ℝ)*t^5*(1-t)^0 := by unfold generalQ; ring
  rw [he]
  have hnon : 0≤1-t := by linarith
  positivity
theorem generalQ_nonneg (y : ℝ) (hlo : -1≤y) (hhi : y≤1) : 0≤generalQ y := by
  by_cases hs0 : y≤(-7/8:ℝ)
  · have ht : 0≤(y-(-1/1:ℝ))/(1/8:ℝ) := by linarith
    have h1 : (y-(-1/1:ℝ))/(1/8:ℝ)≤1 := by linarith
    have H := gq0 ((y-(-1/1:ℝ))/(1/8:ℝ)) ht h1
    convert H using 1 <;> ring
  by_cases hs1 : y≤(-3/4:ℝ)
  · have ht : 0≤(y-(-7/8:ℝ))/(1/8:ℝ) := by linarith
    have h1 : (y-(-7/8:ℝ))/(1/8:ℝ)≤1 := by linarith
    have H := gq1 ((y-(-7/8:ℝ))/(1/8:ℝ)) ht h1
    convert H using 1 <;> ring
  by_cases hs2 : y≤(-1/2:ℝ)
  · have ht : 0≤(y-(-3/4:ℝ))/(1/4:ℝ) := by linarith
    have h1 : (y-(-3/4:ℝ))/(1/4:ℝ)≤1 := by linarith
    have H := gq2 ((y-(-3/4:ℝ))/(1/4:ℝ)) ht h1
    convert H using 1 <;> ring
  by_cases hs3 : y≤(0/1:ℝ)
  · have ht : 0≤(y-(-1/2:ℝ))/(1/2:ℝ) := by linarith
    have h1 : (y-(-1/2:ℝ))/(1/2:ℝ)≤1 := by linarith
    have H := gq3 ((y-(-1/2:ℝ))/(1/2:ℝ)) ht h1
    convert H using 1 <;> ring
  by_cases hs4 : y≤(1/4:ℝ)
  · have ht : 0≤(y-(0/1:ℝ))/(1/4:ℝ) := by linarith
    have h1 : (y-(0/1:ℝ))/(1/4:ℝ)≤1 := by linarith
    have H := gq4 ((y-(0/1:ℝ))/(1/4:ℝ)) ht h1
    convert H using 1 <;> ring
  by_cases hs5 : y≤(5/16:ℝ)
  · have ht : 0≤(y-(1/4:ℝ))/(1/16:ℝ) := by linarith
    have h1 : (y-(1/4:ℝ))/(1/16:ℝ)≤1 := by linarith
    have H := gq5 ((y-(1/4:ℝ))/(1/16:ℝ)) ht h1
    convert H using 1 <;> ring
  by_cases hs6 : y≤(11/32:ℝ)
  · have ht : 0≤(y-(5/16:ℝ))/(1/32:ℝ) := by linarith
    have h1 : (y-(5/16:ℝ))/(1/32:ℝ)≤1 := by linarith
    have H := gq6 ((y-(5/16:ℝ))/(1/32:ℝ)) ht h1
    convert H using 1 <;> ring
  by_cases hs7 : y≤(23/64:ℝ)
  · have ht : 0≤(y-(11/32:ℝ))/(1/64:ℝ) := by linarith
    have h1 : (y-(11/32:ℝ))/(1/64:ℝ)≤1 := by linarith
    have H := gq7 ((y-(11/32:ℝ))/(1/64:ℝ)) ht h1
    convert H using 1 <;> ring
  by_cases hs8 : y≤(93/256:ℝ)
  · have ht : 0≤(y-(23/64:ℝ))/(1/256:ℝ) := by linarith
    have h1 : (y-(23/64:ℝ))/(1/256:ℝ)≤1 := by linarith
    have H := gq8 ((y-(23/64:ℝ))/(1/256:ℝ)) ht h1
    convert H using 1 <;> ring
  by_cases hs9 : y≤(47/128:ℝ)
  · have ht : 0≤(y-(93/256:ℝ))/(1/256:ℝ) := by linarith
    have h1 : (y-(93/256:ℝ))/(1/256:ℝ)≤1 := by linarith
    have H := gq9 ((y-(93/256:ℝ))/(1/256:ℝ)) ht h1
    convert H using 1 <;> ring
  by_cases hs10 : y≤(3/8:ℝ)
  · have ht : 0≤(y-(47/128:ℝ))/(1/128:ℝ) := by linarith
    have h1 : (y-(47/128:ℝ))/(1/128:ℝ)≤1 := by linarith
    have H := gq10 ((y-(47/128:ℝ))/(1/128:ℝ)) ht h1
    convert H using 1 <;> ring
  by_cases hs11 : y≤(1/2:ℝ)
  · have ht : 0≤(y-(3/8:ℝ))/(1/8:ℝ) := by linarith
    have h1 : (y-(3/8:ℝ))/(1/8:ℝ)≤1 := by linarith
    have H := gq11 ((y-(3/8:ℝ))/(1/8:ℝ)) ht h1
    convert H using 1 <;> ring
  have ht : 0≤(y-(1/2:ℝ))/(1/2:ℝ) := by linarith
  have h1 : (y-(1/2:ℝ))/(1/2:ℝ)≤1 := by linarith
  have H := gq12 ((y-(1/2:ℝ))/(1/2:ℝ)) ht h1
  convert H using 1 <;> ring

noncomputable def generalF (y : ℝ) : ℝ := (1-(49/1000:ℝ))*((2*y^2-1)*(4*y^3-3*y))+(49/1000:ℝ)*y
noncomputable def generalG (y : ℝ) : ℝ := (491/1000:ℝ)+(2957/10000:ℝ)*(8*y^4-8*y^2+1)+(2133/10000:ℝ)*(32*y^6-48*y^4+18*y^2-1)
theorem general_pair_majorant (y : ℝ) (hlo : -1≤y) (hhi : y≤1) : |generalF y|≤generalG y := by
  have h : generalG y-generalF y=(1-y)*generalQ y := by unfold generalG generalF generalQ; ring
  have hp : 0≤(1-y)*generalQ y := mul_nonneg (by linarith) (generalQ_nonneg y hlo hhi)
  have h2 : generalG (-y)-generalF (-y)=(1-(-y))*generalQ (-y) := by unfold generalG generalF generalQ; ring
  have hp2 : 0≤(1-(-y))*generalQ (-y) := mul_nonneg (by linarith) (generalQ_nonneg (-y) (by linarith) (by linarith))
  have hf : generalF (-y) = -generalF y := by unfold generalF; ring
  have hg : generalG (-y) = generalG y := by unfold generalG; ring
  rw [hf,hg] at h2
  exact abs_le.mpr ⟨by linarith,by linarith⟩
#print axioms general_pair_majorant
end Erdos287
