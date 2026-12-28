import ActualMultiBandGeometry
import DyadicMultiBandIndex
import HighQuotientMultiBand
import MultiBandPositiveSupply
open Filter
open scoped Topology
namespace Erdos287
set_option maxHeartbeats 2000000
/-- The high-row geometry automatically supplies a fixed positive
fraction of represented sites, and the maximum high mask misses
an arbitrarily small fraction of that family. -/
theorem eventual_actual_multiband_density (R k:ℕ) (hR:0<R) (hk:0<k):
    ∀ᶠ n:ℕ in atTop,∀ M B a p j:ℕ,
      B≤M→M≤B*B→p.Prime→B<p^j→j≤Nat.log p M→5*a≤2*M→
      200*n^7≤M/p^j→M/p^j<(n^5)^(k+1)→
      2*n^7≤p^(Nat.log p M-Nat.log p B)→
      Real.log (2*((p^(Nat.log p M-Nat.log p B):ℕ):ℝ))≤n→
      ∀ A:Finset ℕ,A⊆Finset.Icc a M→compactGapSafe A a M→
      (Nat.lcmUpto M/Nat.lcmUpto B∣∑ d∈A,Nat.lcmUpto M/d)→
      (∀ S⊆Finset.Icc a M,compactGapSafe S a M→
        (Nat.lcmUpto M/Nat.lcmUpto B∣∑ d∈S,Nat.lcmUpto M/d)→S.card≤A.card)→
      ∃ S:Finset ℕ,
        (M:ℝ)/(12800*(p^j:ℕ))≤(k:ℝ)*S.card ∧
        (∀ d∈S,d∈Finset.Icc a M∧p^j∣d) ∧
        (R:ℝ)*(S∩(Finset.Icc a M\A)).card≤S.card := by
  have hcount:=eventual_protected_half_columns_count
  rw [eventually_atTop] at hcount
  obtain ⟨N,hN⟩:=hcount
  filter_upwards [eventual_high_quotient_multiband_density R k 5 7 hR hk (by decide),eventually_ge_atTop (max N 64)] with n hn hnN
  intro M B a p j hB hBsq hp hj hje ha hwidth hheight hQ hlog A hA hg hpass hmax
  let I:=multibandIndices n
  let J:=protectedHalfColumns p
  have hn64:64≤n:=(le_max_right _ _).trans hnN
  have hnN':N≤n:=(le_max_left _ _).trans hnN
  obtain ⟨hgeom,hdis,hI⟩:=multiband_indices_geometry n hn64 p
  have hW:∀ W∈I,100≤M/(p^j*W):=by
    intro W hw
    have hpos:0<p^j*W:=Nat.mul_pos (pow_pos hp.pos _) (by have :=(hgeom W hw).2.2;omega)
    apply (Nat.le_div_iff_mul_le hpos).2
    have hh:200*n^7*p^j≤M:= (Nat.le_div_iff_mul_le (pow_pos hp.pos _)).mp hwidth
    have hWle:W≤n^7:=(hgeom W hw).2.1
    have hmul:=Nat.mul_le_mul_left (100*p^j) hWle
    nlinarith only [hh,hmul]
  have hrect:∀ W∈I,∃ E:Finset ℕ, (M:ℝ)/(320*(p^j:ℕ)*(W:ℝ))≤E.card ∧
      (∀ s∈E,0<s∧s.Coprime p∧s%2=(if p=2 then 1 else 0)) ∧
      ∀ s∈E,∀ q:ℕ,W≤q→q≤2*W→0<s*q∧p^j*(s*q)∈Finset.Icc a M∧s*q≤M/p^j:=by
    intro W hw
    exact actual_multiband_rectangle M (p^j) a W p (pow_pos hp.pos _) (by have :=(hgeom W hw).2.2;omega) hp ha (hW W hw)
  classical
  let E:ℕ→Finset ℕ:=fun W=>if h:W∈I then Classical.choose (hrect W h) else ∅
  have hE:∀ W∈I,(M:ℝ)/(320*(p^j:ℕ)*(W:ℝ))≤(E W).card ∧
    (∀ s∈E W,0<s∧s.Coprime p∧s%2=(if p=2 then 1 else 0)) ∧
    ∀ s∈E W,∀ q:ℕ,W≤q→q≤2*W→0<s*q∧p^j*(s*q)∈Finset.Icc a M∧s*q≤M/p^j:=by
    intro W hw
    simpa [E,hw] using Classical.choose_spec (hrect W hw)
  have hJ:∀ W∈I,∀ q∈J W,q.Prime∧W<q∧q≤2*W∧q.Coprime p:=by
    intro W hw q hq
    obtain ⟨hpr,_,hne,hlo,hhi⟩:=protected_half_columns_geometry p W (hgeom W hw).2.2 q hq
    exact ⟨hpr,hlo,hhi,(Nat.coprime_primes hpr hp).2 hne⟩
  have hden:∀ W∈I,(W:ℝ)/(5*Real.log (2*(W:ℝ)))≤(J W).card:=by
    intro W hw
    have hn1:0<n:=by omega
    have hle:n≤n^5:=by simpa using Nat.pow_le_pow_right hn1 (show 1≤5 by decide)
    exact hN W (hnN'.trans (hle.trans (hgeom W hw).1)) p
  let S:=I.biUnion (fun W=>(E W ×ˢ J W).image (fun z=>p^j*z.1*z.2))
  have hsite:∀ W∈I,∀ s∈E W,∀ q∈J W,0<s*q∧s*q<(n^5)^(k+1)∧p^j*(s*q)∈Finset.Icc a M:=by
    intro W hw s hs q hq
    have h:=(hE W hw).2.2 s hs q (hJ W hw q hq).2.1.le (hJ W hw q hq).2.2.1
    exact ⟨h.1,h.2.2.trans_lt hheight,h.2.1⟩
  have hsmall:=hn M B a p j hB hBsq hp hj hje hlog A I E J hA hg hpass hmax hdis
    (fun W hw=>⟨(hgeom W hw).1,(hgeom W hw).2.1,(Nat.mul_le_mul_left 2 (hgeom W hw).2.1).trans hQ⟩)
    hJ (fun W hw s hs=>⟨((hE W hw).2.1 s hs).1,((hE W hw).2.1 s hs).2.1⟩) hsite hden
  refine ⟨S,?_,?_,hsmall⟩
  · have hH:(0:ℝ)≤(M:ℝ)/(p^j:ℕ):=by positivity
    have hsupply:=multiband_positive_supply I E J (p^j) (n^5) (M/p^j) k (n^7) ((M:ℝ)/(p^j:ℕ)) 5 320 (1/8)
      (pow_pos hp.pos _) ((show 1<64^5 by decide).trans_le (Nat.pow_le_pow_left hn64 _)) hheight hH (by norm_num) (by norm_num) (by norm_num)
      (fun W hw q hq=>⟨(hJ W hw q hq).1,(hgeom W hw).1.trans (hJ W hw q hq).2.1.le⟩)
      (fun W hw s hs q hq=>by have h:=(hE W hw).2.2 s hs q (hJ W hw q hq).2.1.le (hJ W hw q hq).2.2.1;exact ⟨h.1,h.2.2⟩)
      hdis (fun W hw=>⟨by have :=(hgeom W hw).2.2;omega,(hgeom W hw).2.1⟩)
      (fun W hw=>by convert (hE W hw).1 using 1 <;> push_cast <;> ring)
      hden ((show 1<64^7 by decide).trans_le (Nat.pow_le_pow_left hn64 _)) (by exact_mod_cast hI)
    change _≤(k:ℝ)*S.card at hsupply
    convert hsupply using 1 <;> push_cast <;> ring
  · intro d hd
    obtain ⟨W,hw,hmem⟩:=Finset.mem_biUnion.mp hd
    obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hmem
    obtain ⟨hs,hq⟩:=Finset.mem_product.mp hz
    exact ⟨by simpa [mul_assoc] using (hsite W hw z.1 hs z.2 hq).2.2,by rw [mul_assoc];exact dvd_mul_right _ _⟩
#print axioms eventual_actual_multiband_density
end Erdos287
