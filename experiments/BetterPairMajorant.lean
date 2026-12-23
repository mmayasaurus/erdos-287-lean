module
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Basic.Real.Basic
@[expose] public section
namespace Erdos287
noncomputable def betterQ (y : ℝ) : ℝ := (547/1000:ℝ)*y^0+(-1203/500:ℝ)*y^1+(-141/250:ℝ)*y^2+(9201/1000:ℝ)*y^3+(141/250:ℝ)*y^4+(-906/125:ℝ)*y^5
private theorem bq0 (t : ℝ) (ht : 0≤t) (h1 : t≤1) : 0≤betterQ ((-1/1:ℝ)+(1/8:ℝ)*t) := by
  have he : betterQ ((-1/1:ℝ)+(1/8:ℝ)*t) = (1/1:ℝ)*t^0*(1-t)^5 + (27829/8000:ℝ)*t^1*(1-t)^4 + (11929/2560:ℝ)*t^2*(1-t)^3 + (1525529/512000:ℝ)*t^3*(1-t)^2 + (184993/204800:ℝ)*t^4*(1-t)^1 + (214337/2048000:ℝ)*t^5*(1-t)^0 := by unfold betterQ; ring
  rw [he]
  have hnon : 0≤1-t := by linarith
  positivity
private theorem bq1 (t : ℝ) (ht : 0≤t) (h1 : t≤1) : 0≤betterQ ((-7/8:ℝ)+(1/16:ℝ)*t) := by
  have he : betterQ ((-7/8:ℝ)+(1/16:ℝ)*t) = (214337/2048000:ℝ)*t^0*(1-t)^5 + (10921/32768:ℝ)*t^1*(1-t)^4 + (1596643/4096000:ℝ)*t^2*(1-t)^3 + (1675307/8192000:ℝ)*t^3*(1-t)^2 + (1636201/32768000:ℝ)*t^4*(1-t)^1 + (86513/13107200:ℝ)*t^5*(1-t)^0 := by unfold betterQ; ring
  rw [he]
  have hnon : 0≤1-t := by linarith
  positivity
private theorem bq2 (t : ℝ) (ht : 0≤t) (h1 : t≤1) : 0≤betterQ ((-13/16:ℝ)+(1/16:ℝ)*t) := by
  have he : betterQ ((-13/16:ℝ)+(1/16:ℝ)*t) = (86513/13107200:ℝ)*t^0*(1-t)^5 + (16457/1024000:ℝ)*t^1*(1-t)^4 + (56573/819200:ℝ)*t^2*(1-t)^3 + (1367/8192:ℝ)*t^3*(1-t)^2 + (20263/128000:ℝ)*t^4*(1-t)^1 + (653/12800:ℝ)*t^5*(1-t)^0 := by unfold betterQ; ring
  rw [he]
  have hnon : 0≤1-t := by linarith
  positivity
private theorem bq3 (t : ℝ) (ht : 0≤t) (h1 : t≤1) : 0≤betterQ ((-3/4:ℝ)+(1/4:ℝ)*t) := by
  have he : betterQ ((-3/4:ℝ)+(1/4:ℝ)*t) = (653/12800:ℝ)*t^0*(1-t)^5 + (41099/64000:ℝ)*t^1*(1-t)^4 + (35321/12800:ℝ)*t^2*(1-t)^3 + (28261/6400:ℝ)*t^3*(1-t)^2 + (47603/16000:ℝ)*t^4*(1-t)^1 + (1153/1600:ℝ)*t^5*(1-t)^0 := by unfold betterQ; ring
  rw [he]
  have hnon : 0≤1-t := by linarith
  positivity
private theorem bq4 (t : ℝ) (ht : 0≤t) (h1 : t≤1) : 0≤betterQ ((-1/2:ℝ)+(1/2:ℝ)*t) := by
  have he : betterQ ((-1/2:ℝ)+(1/2:ℝ)*t) = (1153/1600:ℝ)*t^0*(1-t)^5 + (4859/1000:ℝ)*t^1*(1-t)^4 + (88919/8000:ℝ)*t^2*(1-t)^3 + (10141/1000:ℝ)*t^3*(1-t)^2 + (1969/500:ℝ)*t^4*(1-t)^1 + (547/1000:ℝ)*t^5*(1-t)^0 := by unfold betterQ; ring
  rw [he]
  have hnon : 0≤1-t := by linarith
  positivity
private theorem bq5 (t : ℝ) (ht : 0≤t) (h1 : t≤1) : 0≤betterQ ((0/1:ℝ)+(1/4:ℝ)*t) := by
  have he : betterQ ((0/1:ℝ)+(1/4:ℝ)*t) = (547/1000:ℝ)*t^0*(1-t)^5 + (4267/2000:ℝ)*t^1*(1-t)^4 + (2423/800:ℝ)*t^2*(1-t)^3 + (121537/64000:ℝ)*t^3*(1-t)^2 + (32831/64000:ℝ)*t^4*(1-t)^1 + (629/12800:ℝ)*t^5*(1-t)^0 := by unfold betterQ; ring
  rw [he]
  have hnon : 0≤1-t := by linarith
  positivity
private theorem bq6 (t : ℝ) (ht : 0≤t) (h1 : t≤1) : 0≤betterQ ((1/4:ℝ)+(1/16:ℝ)*t) := by
  have he : betterQ ((1/4:ℝ)+(1/16:ℝ)*t) = (629/12800:ℝ)*t^0*(1-t)^5 + (22897/128000:ℝ)*t^1*(1-t)^4 + (251167/1024000:ℝ)*t^2*(1-t)^3 + (127163/819200:ℝ)*t^3*(1-t)^2 + (181511/4096000:ℝ)*t^4*(1-t)^1 + (302587/65536000:ℝ)*t^5*(1-t)^0 := by unfold betterQ; ring
  rw [he]
  have hnon : 0≤1-t := by linarith
  positivity
private theorem bq7 (t : ℝ) (ht : 0≤t) (h1 : t≤1) : 0≤betterQ ((5/16:ℝ)+(1/64:ℝ)*t) := by
  have he : betterQ ((5/16:ℝ)+(1/64:ℝ)*t) = (302587/65536000:ℝ)*t^0*(1-t)^5 + (4660499/262144000:ℝ)*t^1*(1-t)^4 + (2773627/104857600:ℝ)*t^2*(1-t)^3 + (39564131/2097152000:ℝ)*t^3*(1-t)^2 + (107450759/16777216000:ℝ)*t^4*(1-t)^1 + (11126603/13421772800:ℝ)*t^5*(1-t)^0 := by unfold betterQ; ring
  rw [he]
  have hnon : 0≤1-t := by linarith
  positivity
private theorem bq8 (t : ℝ) (ht : 0≤t) (h1 : t≤1) : 0≤betterQ ((21/64:ℝ)+(1/128:ℝ)*t) := by
  have he : betterQ ((21/64:ℝ)+(1/128:ℝ)*t) = (11126603/13421772800:ℝ)*t^0*(1-t)^5 + (404692189/134217728000:ℝ)*t^1*(1-t)^4 + (111538711/26843545600:ℝ)*t^2*(1-t)^3 + (715449277/268435456000:ℝ)*t^3*(1-t)^2 + (167682487/214748364800:ℝ)*t^4*(1-t)^1 + (181508537/2147483648000:ℝ)*t^5*(1-t)^0 := by unfold betterQ; ring
  rw [he]
  have hnon : 0≤1-t := by linarith
  positivity
private theorem bq9 (t : ℝ) (ht : 0≤t) (h1 : t≤1) : 0≤betterQ ((43/128:ℝ)+(1/512:ℝ)*t) := by
  have he : betterQ ((43/128:ℝ)+(1/512:ℝ)*t) = (181508537/2147483648000:ℝ)*t^0*(1-t)^5 + (572177711/1717986918400:ℝ)*t^1*(1-t)^4 + (8782115533/17179869184000:ℝ)*t^2*(1-t)^3 + (5229275711/13743895347200:ℝ)*t^3*(1-t)^2 + (75315415549/549755813888000:ℝ)*t^4*(1-t)^1 + (8433121603/439804651110400:ℝ)*t^5*(1-t)^0 := by unfold betterQ; ring
  rw [he]
  have hnon : 0≤1-t := by linarith
  positivity
private theorem bq10 (t : ℝ) (ht : 0≤t) (h1 : t≤1) : 0≤betterQ ((173/512:ℝ)+(1/512:ℝ)*t) := by
  have he : betterQ ((173/512:ℝ)+(1/512:ℝ)*t) = (8433121603/439804651110400:ℝ)*t^0*(1-t)^5 + (60197208977/1099511627776000:ℝ)*t^1*(1-t)^4 + (14151892099/274877906944000:ℝ)*t^2*(1-t)^3 + (2435165177/137438953472000:ℝ)*t^3*(1-t)^2 + (564320827/137438953472000:ℝ)*t^4*(1-t)^1 + (6316021/2748779069440:ℝ)*t^5*(1-t)^0 := by unfold betterQ; ring
  rw [he]
  have hnon : 0≤1-t := by linarith
  positivity
private theorem bq11 (t : ℝ) (ht : 0≤t) (h1 : t≤1) : 0≤betterQ ((87/256:ℝ)+(1/256:ℝ)*t) := by
  have he : betterQ ((87/256:ℝ)+(1/256:ℝ)*t) = (6316021/2748779069440:ℝ)*t^0*(1-t)^5 + (225523381/8589934592000:ℝ)*t^1*(1-t)^4 + (19233637/107374182400:ℝ)*t^2*(1-t)^3 + (5408009/13421772800:ℝ)*t^3*(1-t)^2 + (6073361/16777216000:ℝ)*t^4*(1-t)^1 + (47917/419430400:ℝ)*t^5*(1-t)^0 := by unfold betterQ; ring
  rw [he]
  have hnon : 0≤1-t := by linarith
  positivity
private theorem bq12 (t : ℝ) (ht : 0≤t) (h1 : t≤1) : 0≤betterQ ((11/32:ℝ)+(1/32:ℝ)*t) := by
  have he : betterQ ((11/32:ℝ)+(1/32:ℝ)*t) = (47917/419430400:ℝ)*t^0*(1-t)^5 + (1176991/524288000:ℝ)*t^1*(1-t)^4 + (921967/65536000:ℝ)*t^2*(1-t)^3 + (490213/16384000:ℝ)*t^3*(1-t)^2 + (42653/1638400:ℝ)*t^4*(1-t)^1 + (16487/2048000:ℝ)*t^5*(1-t)^0 := by unfold betterQ; ring
  rw [he]
  have hnon : 0≤1-t := by linarith
  positivity
private theorem bq13 (t : ℝ) (ht : 0≤t) (h1 : t≤1) : 0≤betterQ ((3/8:ℝ)+(1/8:ℝ)*t) := by
  have he : betterQ ((3/8:ℝ)+(1/8:ℝ)*t) = (16487/2048000:ℝ)*t^0*(1-t)^5 + (19891/204800:ℝ)*t^1*(1-t)^4 + (209219/512000:ℝ)*t^2*(1-t)^3 + (92591/128000:ℝ)*t^3*(1-t)^2 + (18109/32000:ℝ)*t^4*(1-t)^1 + (259/1600:ℝ)*t^5*(1-t)^0 := by unfold betterQ; ring
  rw [he]
  have hnon : 0≤1-t := by linarith
  positivity
private theorem bq14 (t : ℝ) (ht : 0≤t) (h1 : t≤1) : 0≤betterQ ((1/2:ℝ)+(1/2:ℝ)*t) := by
  have he : betterQ ((1/2:ℝ)+(1/2:ℝ)*t) = (259/1600:ℝ)*t^0*(1-t)^5 + (7133/4000:ℝ)*t^1*(1-t)^4 + (54161/8000:ℝ)*t^2*(1-t)^3 + (41023/4000:ℝ)*t^3*(1-t)^2 + (2171/400:ℝ)*t^4*(1-t)^1 + (47/500:ℝ)*t^5*(1-t)^0 := by unfold betterQ; ring
  rw [he]
  have hnon : 0≤1-t := by linarith
  positivity
theorem betterQ_nonneg (y : ℝ) (hlo : -1≤y) (hhi : y≤1) : 0≤betterQ y := by
  by_cases hs0 : y≤(-7/8:ℝ)
  · have ht : 0≤(y-(-1/1:ℝ))/(1/8:ℝ) := by linarith
    have h1 : (y-(-1/1:ℝ))/(1/8:ℝ)≤1 := by linarith
    have H := bq0 ((y-(-1/1:ℝ))/(1/8:ℝ)) ht h1
    convert H using 1 <;> ring
  by_cases hs1 : y≤(-13/16:ℝ)
  · have ht : 0≤(y-(-7/8:ℝ))/(1/16:ℝ) := by linarith
    have h1 : (y-(-7/8:ℝ))/(1/16:ℝ)≤1 := by linarith
    have H := bq1 ((y-(-7/8:ℝ))/(1/16:ℝ)) ht h1
    convert H using 1 <;> ring
  by_cases hs2 : y≤(-3/4:ℝ)
  · have ht : 0≤(y-(-13/16:ℝ))/(1/16:ℝ) := by linarith
    have h1 : (y-(-13/16:ℝ))/(1/16:ℝ)≤1 := by linarith
    have H := bq2 ((y-(-13/16:ℝ))/(1/16:ℝ)) ht h1
    convert H using 1 <;> ring
  by_cases hs3 : y≤(-1/2:ℝ)
  · have ht : 0≤(y-(-3/4:ℝ))/(1/4:ℝ) := by linarith
    have h1 : (y-(-3/4:ℝ))/(1/4:ℝ)≤1 := by linarith
    have H := bq3 ((y-(-3/4:ℝ))/(1/4:ℝ)) ht h1
    convert H using 1 <;> ring
  by_cases hs4 : y≤(0/1:ℝ)
  · have ht : 0≤(y-(-1/2:ℝ))/(1/2:ℝ) := by linarith
    have h1 : (y-(-1/2:ℝ))/(1/2:ℝ)≤1 := by linarith
    have H := bq4 ((y-(-1/2:ℝ))/(1/2:ℝ)) ht h1
    convert H using 1 <;> ring
  by_cases hs5 : y≤(1/4:ℝ)
  · have ht : 0≤(y-(0/1:ℝ))/(1/4:ℝ) := by linarith
    have h1 : (y-(0/1:ℝ))/(1/4:ℝ)≤1 := by linarith
    have H := bq5 ((y-(0/1:ℝ))/(1/4:ℝ)) ht h1
    convert H using 1 <;> ring
  by_cases hs6 : y≤(5/16:ℝ)
  · have ht : 0≤(y-(1/4:ℝ))/(1/16:ℝ) := by linarith
    have h1 : (y-(1/4:ℝ))/(1/16:ℝ)≤1 := by linarith
    have H := bq6 ((y-(1/4:ℝ))/(1/16:ℝ)) ht h1
    convert H using 1 <;> ring
  by_cases hs7 : y≤(21/64:ℝ)
  · have ht : 0≤(y-(5/16:ℝ))/(1/64:ℝ) := by linarith
    have h1 : (y-(5/16:ℝ))/(1/64:ℝ)≤1 := by linarith
    have H := bq7 ((y-(5/16:ℝ))/(1/64:ℝ)) ht h1
    convert H using 1 <;> ring
  by_cases hs8 : y≤(43/128:ℝ)
  · have ht : 0≤(y-(21/64:ℝ))/(1/128:ℝ) := by linarith
    have h1 : (y-(21/64:ℝ))/(1/128:ℝ)≤1 := by linarith
    have H := bq8 ((y-(21/64:ℝ))/(1/128:ℝ)) ht h1
    convert H using 1 <;> ring
  by_cases hs9 : y≤(173/512:ℝ)
  · have ht : 0≤(y-(43/128:ℝ))/(1/512:ℝ) := by linarith
    have h1 : (y-(43/128:ℝ))/(1/512:ℝ)≤1 := by linarith
    have H := bq9 ((y-(43/128:ℝ))/(1/512:ℝ)) ht h1
    convert H using 1 <;> ring
  by_cases hs10 : y≤(87/256:ℝ)
  · have ht : 0≤(y-(173/512:ℝ))/(1/512:ℝ) := by linarith
    have h1 : (y-(173/512:ℝ))/(1/512:ℝ)≤1 := by linarith
    have H := bq10 ((y-(173/512:ℝ))/(1/512:ℝ)) ht h1
    convert H using 1 <;> ring
  by_cases hs11 : y≤(11/32:ℝ)
  · have ht : 0≤(y-(87/256:ℝ))/(1/256:ℝ) := by linarith
    have h1 : (y-(87/256:ℝ))/(1/256:ℝ)≤1 := by linarith
    have H := bq11 ((y-(87/256:ℝ))/(1/256:ℝ)) ht h1
    convert H using 1 <;> ring
  by_cases hs12 : y≤(3/8:ℝ)
  · have ht : 0≤(y-(11/32:ℝ))/(1/32:ℝ) := by linarith
    have h1 : (y-(11/32:ℝ))/(1/32:ℝ)≤1 := by linarith
    have H := bq12 ((y-(11/32:ℝ))/(1/32:ℝ)) ht h1
    convert H using 1 <;> ring
  by_cases hs13 : y≤(1/2:ℝ)
  · have ht : 0≤(y-(3/8:ℝ))/(1/8:ℝ) := by linarith
    have h1 : (y-(3/8:ℝ))/(1/8:ℝ)≤1 := by linarith
    have H := bq13 ((y-(3/8:ℝ))/(1/8:ℝ)) ht h1
    convert H using 1 <;> ring
  have ht : 0≤(y-(1/2:ℝ))/(1/2:ℝ) := by linarith
  have h1 : (y-(1/2:ℝ))/(1/2:ℝ)≤1 := by linarith
  have H := bq14 ((y-(1/2:ℝ))/(1/2:ℝ)) ht h1
  convert H using 1 <;> ring

noncomputable def pairF (y : ℝ) : ℝ := (1-(47/2000:ℝ))*((2*y^2-1)*(4*y^3-3*y))+(47/2000:ℝ)*y
noncomputable def pairG (y : ℝ) : ℝ := (2+(8*y^4-8*y^2+1)+(32*y^6-48*y^4+18*y^2-1))/4 + (47/2000:ℝ)*(((8*y^4-8*y^2+1)-1)/4+(8*y^4-8*y^2+1)-(32*y^6-48*y^4+18*y^2-1))
theorem better_pair_majorant (y : ℝ) (hlo : -1≤y) (hhi : y≤1) : |pairF y|≤pairG y := by
  have h : pairG y-pairF y=(1-y)*betterQ y := by unfold pairG pairF betterQ; ring
  have hp : 0≤(1-y)*betterQ y := mul_nonneg (by linarith) (betterQ_nonneg y hlo hhi)
  have h2 : pairG (-y)-pairF (-y)=(1-(-y))*betterQ (-y) := by unfold pairG pairF betterQ; ring
  have hp2 : 0≤(1-(-y))*betterQ (-y) := mul_nonneg (by linarith) (betterQ_nonneg (-y) (by linarith) (by linarith))
  have hf : pairF (-y) = -pairF y := by unfold pairF; ring
  have hg : pairG (-y) = pairG y := by unfold pairG; ring
  rw [hf,hg] at h2
  exact abs_le.mpr ⟨by linarith,by linarith⟩
#print axioms better_pair_majorant
end Erdos287
