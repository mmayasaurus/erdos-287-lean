import FrozenPositiveBitset
open scoped BigOperators
namespace CoreFixture
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def B : ℕ := 942480
def T : Finset ℕ := (Finset.Ioo 500 1500).filter (fun n=>n∣B)
def F : Finset ℕ := Finset.Icc 500 1500\T
def H : Finset ℕ := {560,561}
def us : List ℕ := [504,510,528,595,612,616,630,660,680,693,714,720,748,765,770,792,816,840,880,924,935,952,990,1008,1020,1071,1122,1155,1190,1224,1232,1260,1309,1320,1360,1386,1428,1496]
theorem core_eq : adjacentCore T=H := by decide +kernel
theorem u_eq : T\H=us.toFinset := by decide +kernel
theorem fixture_count : T.card=40 ∧ H.card=2 ∧ (T\H).card=38 := by decide +kernel
def bits := positiveBits (fun n=>B/n) us
theorem reject560 : bits.testBit (43614-B/560)=false := by decide +kernel
theorem reject561 : bits.testBit (43614-B/561)=false := by decide +kernel
theorem rejectBoth : bits.testBit (43614-B/560-B/561)=false := by decide +kernel
/-- A genuine bounded-core geometry with 2^38 independent tail masks
per surviving branch. The interior residual target 43614 is excluded.
This is a prescribed residual integer, not a full sum-one example. -/
theorem reject_target : ¬∃ Y⊆T,gapSafe (F∪Y) 500 1500 ∧ ∑ n∈Y,B/n=43614 := by
  classical
  rintro ⟨Y,hYT,hYg,hYK⟩
  let X := Y∩H
  let V := Y\H
  have hU : V⊆T\H := by
    intro n hn
    exact Finset.mem_sdiff.mpr ⟨hYT (Finset.mem_sdiff.mp hn).1,(Finset.mem_sdiff.mp hn).2⟩
  have hj : X∪V=Y := by ext n; simp [X,V]
  have hd : Disjoint X V := Finset.disjoint_left.mpr (fun n hn hv=>(Finset.mem_sdiff.mp hv).2 (Finset.mem_inter.mp hn).2)
  rw [←hj,Finset.sum_union hd] at hYK
  have hgap := hYg.2.2 560 (by decide) (by decide)
  have hnF560 : 560∉F := by decide +kernel
  have hnF561 : 561∉F := by decide +kernel
  have hcase : X={560} ∨ X={561} ∨ X=H := by
    have hn : 560∈Y ∨ 561∈Y := hgap.imp (fun h=>(Finset.mem_union.mp h).resolve_left hnF560) (fun h=>(Finset.mem_union.mp h).resolve_left hnF561)
    by_cases h0:560∈Y <;> by_cases h1:561∈Y
    · right;right; ext n; simp only [X,Finset.mem_inter]; constructor
      · exact fun h=>h.2
      · intro h
        have he : n=560 ∨ n=561 := by simpa [H] using h
        refine ⟨he.elim (fun he=>he.symm ▸ h0) (fun he=>he.symm ▸ h1),h⟩
    · left; ext n; simp [X,H]; constructor
      · rintro ⟨hy,h|h⟩
        · exact h
        · exact False.elim (h1 (h ▸ hy))
      · rintro rfl; simp [h0]
    · right;left; ext n; simp [X,H]; constructor
      · rintro ⟨hy,h|h⟩
        · exact False.elim (h0 (h ▸ hy))
        · exact h
      · rintro rfl; simp [h1]
    · exact False.elim (hn.elim h0 h1)
  have hnd : us.Nodup := by decide
  have hbits := positiveBits_complete (fun n=>B/n) V us (by rwa [←u_eq]) hnd
  change bits.testBit (∑ n∈V,B/n)=true at hbits
  rcases hcase with h|h|h
  · rw [h,Finset.sum_singleton] at hYK
    have he : (∑ n∈V,B/n)=43614-B/560 := by omega
    rw [he,reject560] at hbits; contradiction
  · rw [h,Finset.sum_singleton] at hYK
    have he : (∑ n∈V,B/n)=43614-B/561 := by omega
    rw [he,reject561] at hbits; contradiction
  · rw [h] at hYK
    have hsum : ∑ n∈H,B/n=B/560+B/561 := by decide +kernel
    rw [hsum] at hYK
    have he : (∑ n∈V,B/n)=43614-B/560-B/561 := by omega
    rw [he,rejectBoth] at hbits; contradiction
#print axioms reject_target
end CoreFixture
