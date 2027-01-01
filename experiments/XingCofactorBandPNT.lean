import XingCofactorBandSum
import AnchorQuantitativePrimeBand
open scoped BigOperators Topology
open Filter
namespace Erdos287
open Classical
noncomputable section
/-- For a finite family of prescribed disjoint prime bands, ordinary
PNT provides the entire weighted frozen-site loss. The coefficient
is the sum of band widths times their cofactor menu sizes. -/
theorem xing_cofactor_band_pnt (I:Finset ℕ) (C:ℕ→Finset ℕ) (l u:ℕ→ℝ) (H:ℕ)
    (hH:0<H)
    (hgeom:∀ i∈I,0<l i∧l i<u i∧u i≤1∧1/(H:ℝ)≤l i)
    (hC:∀ i∈I,∀ j∈C i,0<j∧j≤H)
    (hsep:∀ i∈I,∀ j∈I,i≠j→u i≤l j∨u j≤l i):
    ∃ B:ℕ,∀ M≥B,∀ K:ℕ,∀ A T U P:Finset ℕ,
      A⊆U→T⊆U→Disjoint A T→T⊆P→P⊆U→(∀ n∈U,0<n∧n≤M)→
      (∀ i∈I,∀ p:ℕ,p.Prime→l i*M<p→(p:ℝ)≤u i*M→¬p∣K)→
      (∀ i∈I,∀ p:ℕ,p.Prime→l i*M<p→(p:ℝ)≤u i*M→∀ j∈C i,j*p∈P)→
      (-(∑ n∈T,(1:ℚ)/n)).den∣K→
      ((∑ n∈T,(1:ℚ)/n):ℝ)+(∑ i∈I,(u i-l i)*(C i).card)/(2*Real.log M)≤
        ((∑ n∈P,(1:ℚ)/n):ℝ) := by
  have hcount:∀ i∈I,∃ B:ℕ,∀ M≥B,∃ O:Finset ℕ,
      ((u i-l i)/2)*(M:ℝ)≤(O.card:ℝ)*Real.log M ∧
        ∀ p∈O,p.Prime∧l i*M<p∧(p:ℝ)≤u i*M:=by
    intro i hi
    exact eventually_prime_count_band _ _ (hgeom i hi).1 (hgeom i hi).2.1 (hgeom i hi).2.2.1
  let b:=fun i:ℕ=>if h:i∈I then Classical.choose (hcount i h) else 0
  have hb:∀ i∈I,∀ M≥b i,∃ O:Finset ℕ,
      ((u i-l i)/2)*(M:ℝ)≤(O.card:ℝ)*Real.log M ∧
        ∀ p∈O,p.Prime∧l i*M<p∧(p:ℝ)≤u i*M:=by
    intro i hi
    simpa [b,hi] using Classical.choose_spec (hcount i hi)
  have hlog:∀ᶠ M:ℕ in atTop,7*(H:ℝ)<Real.log ((1/(H:ℝ))*M)∧(H:ℝ)<(1/(H:ℝ))*M:=by
    have ht:Tendsto (fun M:ℕ=>(1/(H:ℝ))*M) atTop atTop:=
      tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)
    exact (Real.tendsto_log_atTop.comp ht).eventually (eventually_gt_atTop _) |>.and (ht.eventually (eventually_gt_atTop _))
  obtain ⟨L,hL⟩:=eventually_atTop.mp hlog
  refine ⟨max (L+2) (∑ i∈I,b i),?_⟩
  intro M hM K A T U P hA hT hd hp hP hU hk hband hg
  have hM0:(0:ℝ)<M:=by have h:= (le_max_left (L+2) (∑ i∈I,b i)).trans hM; exact_mod_cast (show 0<M by omega)
  have hM2:2≤M:=by have h:= (le_max_left (L+2) (∑ i∈I,b i)).trans hM;omega
  have hlogM:0<Real.log (M:ℝ):=Real.log_pos (by exact_mod_cast (show 1<M by omega))
  have hL':L≤M:=by have h:= (le_max_left (L+2) (∑ i∈I,b i)).trans hM;omega
  have hall:∀ i∈I,∃ O:Finset ℕ,
      ((u i-l i)/2)*(M:ℝ)≤(O.card:ℝ)*Real.log M ∧
        ∀ p∈O,p.Prime∧l i*M<p∧(p:ℝ)≤u i*M:=by
    intro i hi
    exact hb i hi M ((Finset.single_le_sum (f:=b) (fun _ _=>Nat.zero_le _) hi).trans ((le_max_right _ _).trans hM))
  let Q:=fun i:ℕ=>if h:i∈I then Classical.choose (hall i h) else ∅
  have hQ:∀ i∈I,((u i-l i)/2)*(M:ℝ)≤((Q i).card:ℝ)*Real.log M ∧
        ∀ p∈Q i,p.Prime∧l i*M<p∧(p:ℝ)≤u i*M:=by
    intro i hi
    simpa [Q,hi] using Classical.choose_spec (hall i hi)
  have hqc:∀ i∈I,∀ p∈Q i,p.Prime∧¬p∣K∧M/p≤H∧0<H∧7*(H:ℝ)<Real.log (p:ℝ)∧H<p:=by
    intro i hi p hp
    obtain ⟨hpr,hlo,hup⟩:=(hQ i hi).2 p hp
    have hlo':(1/(H:ℝ))*(M:ℝ)<p:=(mul_le_mul_of_nonneg_right (hgeom i hi).2.2.2 hM0.le).trans_lt hlo
    have hdiv:(M:ℝ)<(p:ℝ)*(H:ℝ):=(div_lt_iff₀ (show (0:ℝ)<H by positivity)).mp (by simpa [div_eq_mul_inv,mul_comm] using hlo')
    have hh:M<p*H:=by exact_mod_cast hdiv
    have hheight:M/p≤H:=((Nat.div_lt_iff_lt_mul hpr.pos).mpr (by simpa [Nat.mul_comm] using hh)).le
    have hPbig:(H:ℝ)<p:=(hL M hL').2.trans hlo'
    exact ⟨hpr,hk i hi p hpr hlo hup,hheight,hH,(hL M hL').1.trans (Real.log_lt_log (by positivity) hlo'),by exact_mod_cast hPbig⟩
  have hdis:(↑I:Set ℕ).PairwiseDisjoint Q:=by
    intro i hi j hj hne
    apply Finset.disjoint_left.mpr
    intro p hp hq
    obtain ⟨_,ha,hb⟩:=(hQ i hi).2 p hp
    obtain ⟨_,hc,hd⟩:=(hQ j hj).2 p hq
    rcases hsep i hi j hj hne with h|h
    · exact (not_lt_of_ge (hb.trans (mul_le_mul_of_nonneg_right h hM0.le))) hc
    · exact (not_lt_of_ge (hd.trans (mul_le_mul_of_nonneg_right h hM0.le))) ha
  have hs:=xing_cofactor_band_sum A T U P I Q C M K H hA hT hd hp hP hU hqc hC
    (fun i hi p hp j hj=>by
      obtain ⟨hpr,hlo,hup⟩:=(hQ i hi).2 p hp
      exact hband i hi p hpr hlo hup j hj) hdis hg
  have hsr:((∑ n∈T,(1:ℚ)/n):ℝ)+((∑ i∈I,((Q i).card:ℝ)*(C i).card))/M≤((∑ n∈P,(1:ℚ)/n):ℝ):=by
    have hh:=(Rat.cast_le (K:=ℝ)).mpr hs
    push_cast at hh ⊢
    exact hh
  have hsum:=Finset.sum_le_sum (s:=I) (f:=fun i=>((u i-l i)/2)*(M:ℝ)*(C i).card)
    (g:=fun i=>((Q i).card:ℝ)*Real.log M*(C i).card)
    (fun i hi=>mul_le_mul_of_nonneg_right (hQ i hi).1 (by positivity))
  have hsum':(∑ i∈I,(u i-l i)*(C i).card)*(M:ℝ)/2≤
      (∑ i∈I,((Q i).card:ℝ)*(C i).card)*Real.log M:=by
    calc
      _ = ∑ i∈I,((u i-l i)/2)*(M:ℝ)*(C i).card:=by
        rw [div_eq_mul_inv,Finset.sum_mul,Finset.sum_mul];apply Finset.sum_congr rfl;intro i hi;ring
      _ ≤ _ := hsum.trans_eq (by rw [Finset.sum_mul];apply Finset.sum_congr rfl;intro i hi;ring)
  have hpen:(∑ i∈I,(u i-l i)*(C i).card)/(2*Real.log M)≤(∑ i∈I,((Q i).card:ℝ)*(C i).card)/M:=by
    apply (div_le_div_iff₀ (by positivity) hM0).mpr
    linarith
  linarith
#print axioms xing_cofactor_band_pnt
end
end Erdos287
