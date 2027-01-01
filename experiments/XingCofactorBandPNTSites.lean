import XingLogGapTargetFraction
import AnchorQuantitativePrimeBand
open scoped BigOperators Topology
open Filter
namespace Erdos287
open Classical
noncomputable section
/-- For a finite family of prescribed disjoint prime bands, ordinary
PNT provides the entire weighted frozen-site loss. The coefficient
is the sum of band widths times their cofactor menu sizes. -/
theorem xing_cofactor_band_pnt_sites (I:Finset ℕ) (C:ℕ→Finset ℕ) (l u:ℕ→ℝ) (H:ℕ)
    (hH:0<H)
    (hgeom:∀ i∈I,0<l i∧l i<u i∧u i≤1∧1/(H:ℝ)≤l i)
    (hC:∀ i∈I,∀ j∈C i,0<j∧j≤H)
    (hsep:∀ i∈I,∀ j∈I,i≠j→u i≤l j∨u j≤l i):
    ∃ B:ℕ,∀ M≥B,∀ K a:ℕ,
      (∀ i∈I,∀ p:ℕ,p.Prime→l i*M<p→(p:ℝ)≤u i*M→¬p∣K)→
      (∀ i∈I,∀ p:ℕ,p.Prime→l i*M<p→(p:ℝ)≤u i*M→∀ j∈C i,j*p∈Finset.Icc a M)→
      ∃ F⊆Finset.Icc a M,
        (∑ i∈I,(u i-l i)*(C i).card)*(M:ℝ)/2≤(F.card:ℝ)*Real.log M ∧
        (∀ n∈F,∃ p e:ℕ,p.Prime∧0<e∧M/p^e≤H∧0<H∧7*(H:ℝ)<Real.log (p:ℝ)∧¬p^e∣K∧p^e∣n) := by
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
  intro M hM K a hk hband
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
  let F:=I.biUnion (fun i=>(Q i×ˢC i).image (fun v=>v.2*v.1))
  have hinj (i:ℕ) (hi:i∈I):Set.InjOn (fun v:ℕ×ℕ=>v.2*v.1) (↑(Q i×ˢC i):Set (ℕ×ℕ)):=by
    intro v hv w hw he
    change v.2*v.1=w.2*w.1 at he
    obtain ⟨hvQ,hvC⟩:=Finset.mem_product.mp hv
    obtain ⟨hwQ,hwC⟩:=Finset.mem_product.mp hw
    have hp:v.1.Prime:=(hqc i hi _ hvQ).1
    have hdiv:v.1∣w.2*w.1:=by rw [←he];exact dvd_mul_left _ _
    have hnot:¬v.1∣w.2:=fun h=>(not_le_of_gt ((hC i hi _ hwC).2.trans_lt (hqc i hi _ hvQ).2.2.2.2.2)) (Nat.le_of_dvd (hC i hi _ hwC).1 h)
    have hpw:v.1∣w.1:=(hp.dvd_mul.mp hdiv).resolve_left hnot
    have heq:v.1=w.1:=((hqc i hi _ hwQ).1.eq_one_or_self_of_dvd _ hpw).resolve_left hp.ne_one
    have h2:v.2=w.2:=by rw [heq] at he;exact Nat.eq_of_mul_eq_mul_right (hqc i hi _ hwQ).1.pos he
    exact Prod.ext heq h2
  have hum:(↑I:Set ℕ).PairwiseDisjoint (fun i=>(Q i×ˢC i).image (fun v=>v.2*v.1)):=by
    intro i hi j hj hne
    apply Finset.disjoint_left.mpr
    intro n hn hm
    obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp hn
    obtain ⟨w,hw,he⟩:=Finset.mem_image.mp hm
    obtain ⟨hvQ,hvC⟩:=Finset.mem_product.mp hv
    obtain ⟨hwQ,hwC⟩:=Finset.mem_product.mp hw
    have hp:v.1.Prime:=(hqc i hi _ hvQ).1
    have hdiv:v.1∣w.2*w.1:=by rw [he];exact dvd_mul_left _ _
    have hnot:¬v.1∣w.2:=fun h=>(not_le_of_gt ((hC j hj _ hwC).2.trans_lt (hqc i hi _ hvQ).2.2.2.2.2)) (Nat.le_of_dvd (hC j hj _ hwC).1 h)
    have hpw:v.1∣w.1:=(hp.dvd_mul.mp hdiv).resolve_left hnot
    have heq:v.1=w.1:=((hqc j hj _ hwQ).1.eq_one_or_self_of_dvd _ hpw).resolve_left hp.ne_one
    exact Finset.disjoint_left.mp (hdis hi hj hne) hvQ (by rwa [heq])
  have hcard:F.card=∑ i∈I,(Q i).card*(C i).card:=by
    rw [Finset.card_biUnion hum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.card_image_of_injOn (hinj i hi),Finset.card_product]
  have hsum:=Finset.sum_le_sum (s:=I) (f:=fun i=>((u i-l i)/2)*(M:ℝ)*(C i).card)
    (g:=fun i=>((Q i).card:ℝ)*Real.log M*(C i).card)
    (fun i hi=>mul_le_mul_of_nonneg_right (hQ i hi).1 (by positivity))
  have hsum':(∑ i∈I,(u i-l i)*(C i).card)*(M:ℝ)/2≤
      (∑ i∈I,((Q i).card:ℝ)*(C i).card)*Real.log M:=by
    calc
      _ = ∑ i∈I,((u i-l i)/2)*(M:ℝ)*(C i).card:=by
        rw [div_eq_mul_inv,Finset.sum_mul,Finset.sum_mul];apply Finset.sum_congr rfl;intro i hi;ring
      _ ≤ _ := hsum.trans_eq (by rw [Finset.sum_mul];apply Finset.sum_congr rfl;intro i hi;ring)
  refine ⟨F,?_,?_,?_⟩
  · intro n hn
    obtain ⟨i,hi,hn⟩:=Finset.mem_biUnion.mp hn
    obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp hn
    obtain ⟨hvQ,hvC⟩:=Finset.mem_product.mp hv
    obtain ⟨hpr,hlo,hup⟩:=(hQ i hi).2 _ hvQ
    exact hband i hi _ hpr hlo hup _ hvC
  · rw [hcard]
    push_cast
    exact hsum'
  · intro n hn
    obtain ⟨i,hi,hn⟩:=Finset.mem_biUnion.mp hn
    obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp hn
    obtain ⟨hvQ,hvC⟩:=Finset.mem_product.mp hv
    obtain ⟨hp,hk,hh,h0,hl,_⟩:=hqc i hi _ hvQ
    exact ⟨v.1,1,hp,by decide,by simpa using hh,h0,hl,by simpa using hk,by simp⟩
#print axioms xing_cofactor_band_pnt_sites
end
end Erdos287
