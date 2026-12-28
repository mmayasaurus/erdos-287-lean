import WideBandMean
open Filter
open scoped Topology BigOperators
namespace Erdos287
/-- Exponent shells of doubling width each have uniform positive
prime reciprocal mass. A fixed but arbitrarily large exponent
range therefore provides an arbitrarily large mean. -/
theorem eventual_wide_band_mean (D:ℕ):
    ∃ t:ℕ,6≤t ∧ ∀ᶠ n:ℕ in atTop,∀ p:ℕ,
      (D:ℝ)≤primeReciprocalMean (wideBandPrimes n t p) := by
  let b:=20*D+1
  let t:=6*2^b
  refine ⟨t,by dsimp [t]; exact Nat.le_mul_of_pos_right _ (by positivity),?_⟩
  have hcount:=eventual_protected_half_columns_count
  rw [eventually_atTop] at hcount
  obtain ⟨N,hN⟩:=hcount
  filter_upwards [eventually_ge_atTop (max N 64)] with n hn
  intro p
  let l:=Nat.log 2 n
  have hn64:64≤n:=(le_max_right _ _).trans hn
  have hnN:N≤n:=(le_max_left _ _).trans hn
  have hl:6≤l:=Nat.le_log_of_pow_le (by decide) (by simpa using hn64)
  have hgeom:=wide_band_geometry n t p hn64
  have hinj:Function.Injective (fun e:ℕ=>(2^e:ℕ)):=by
    intro e f h
    have hx:=congrArg (Nat.log 2) h
    simpa [Nat.log_pow (by decide:1<2)] using hx
  let I:=Finset.Icc (6*l) (t*l)
  let F:=fun e:ℕ=>primeReciprocalMean (protectedHalfColumns p (2^e))
  have hsum:primeReciprocalMean (wideBandPrimes n t p)=∑ e∈I,F e:=by
    unfold wideBandPrimes primeReciprocalMean
    rw [Finset.sum_biUnion hgeom.2.1,wideBandIndices,Finset.sum_image]
    · rfl
    · exact hinj.injOn
  have hpos:∀ e:ℕ,0≤F e:=fun e=>Finset.sum_nonneg (fun q hq=>by positivity)
  let L:=fun i:ℕ=>6*2^i*l
  let G:=fun i:ℕ=>Finset.Ico (L i) (L (i+1))
  have hL:∀ i,0<L i:=by intro i;dsimp [L];positivity
  have hnext:∀ i,L (i+1)=2*L i:=by intro i;dsimp [L];rw [pow_succ];ring
  have hmono:Monotone L:=by
    intro i j hij
    exact Nat.mul_le_mul_right l (Nat.mul_le_mul_left 6 (Nat.pow_le_pow_right (by decide) hij))
  have hG:∀ i∈Finset.range b,G i⊆I:=by
    intro i hi e he
    obtain ⟨he1,he2⟩:=Finset.mem_Ico.mp he
    have hi2:i+1≤b:=by have :=Finset.mem_range.mp hi;omega
    have hlo:L 0≤L i:=hmono (Nat.zero_le _)
    have hhi:L (i+1)≤L b:=hmono hi2
    have h0:L 0=6*l:=by simp [L]
    have hb:L b=t*l:=by rfl
    rw [h0] at hlo
    rw [hb] at hhi
    exact Finset.mem_Icc.mpr ⟨hlo.trans he1,he2.le.trans hhi⟩
  have hdis: (↑(Finset.range b):Set ℕ).PairwiseDisjoint G:=by
    intro i hi j hj hne
    apply Finset.disjoint_left.mpr
    intro e he he'
    obtain ⟨hm1,hm2⟩:=Finset.mem_Ico.mp he
    obtain ⟨hm3,hm4⟩:=Finset.mem_Ico.mp he'
    rcases lt_or_gt_of_ne hne with h|h
    · have hh:=hmono (show i+1 ≤ j by omega);omega
    · have hh:=hmono (show j+1 ≤ i by omega);omega
  have hlocal:∀ i∈Finset.range b,(1/20:ℝ)≤∑ e∈G i,F e:=by
    intro i hi
    have hl0:0<(L i:ℝ):=by exact_mod_cast hL i
    have hle:∀ e∈G i,1/(20*(L i:ℝ))≤F e:=by
      intro e he
      have hI:=hG i hi he
      have hW:2^e∈wideBandIndices n t:=Finset.mem_image.mpr ⟨e,hI,rfl⟩
      have hW2:2≤2^e:=(hgeom.1 _ hW).2.2
      have hN':N≤2^e:=by
        have hnle:n≤n^5:=by simpa using Nat.pow_le_pow_right (by omega:0<n) (show 1≤5 by decide)
        exact hnN.trans (hnle.trans (hgeom.1 _ hW).1)
      have hh:=protected_column_reciprocal_lower p (2^e) hW2 (hN _ hN' p)
      have he2:e+1≤2*L i:=by have h:=(Finset.mem_Ico.mp he).2;rw [hnext] at h;omega
      have hlog:Real.log (2*(2^e:ℕ):ℝ)≤2*(L i:ℝ):=by
        push_cast
        rw [←pow_succ',Real.log_pow,Nat.cast_succ]
        have hl2:Real.log 2≤1:=by linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
        have heR:(e:ℝ)+1≤2*(L i:ℝ):=by exact_mod_cast he2
        nlinarith [mul_le_mul_of_nonneg_left hl2 (show 0≤(e:ℝ)+1 by positivity)]
      refine (one_div_le_one_div_of_le (by
        apply mul_pos (by norm_num)
        apply Real.log_pos
        have hh:(2:ℝ)≤(2^e:ℕ):=by exact_mod_cast hW2
        linarith:0<10*Real.log (2*(2^e:ℕ):ℝ)) ?_).trans hh
      linarith
    have hs:=Finset.sum_le_sum hle
    rw [Finset.sum_const,nsmul_eq_mul] at hs
    have hc:(G i).card=L i:=by
      change (Finset.Ico (L i) (L (i+1))).card=L i
      rw [Nat.card_Ico,hnext];omega
    rw [hc] at hs
    convert hs using 1 <;> field_simp <;> norm_num
  have hh:=Finset.sum_le_sum hlocal
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hh
  have hF:∑ i∈Finset.range b,∑ e∈G i,F e≤∑ e∈I,F e:=by
    rw [←Finset.sum_biUnion hdis]
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun e he=>by
      obtain ⟨i,hi,he'⟩:=Finset.mem_biUnion.mp he
      exact hG i hi he') (fun e he hn=>hpos e)
  rw [hsum]
  refine le_trans ?_ (hh.trans hF)
  dsimp [b]
  push_cast
  linarith
#print axioms eventual_wide_band_mean
end Erdos287
