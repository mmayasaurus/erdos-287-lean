import ActualMultiBandOmissionCount
import WideBandAvoidance
open Filter
open scoped Topology BigOperators
namespace Erdos287
set_option maxHeartbeats 2000000
/-- Count all actual omitted multiples in the selected dyadic
prime bands, not only the rectangular sub-pools. For each multiplier
the subset of columns inside the physical interval is zero-free. -/
theorem eventual_wide_band_omission_count (R t:ℕ) (hR:0<R) (ht:6≤t):
    ∀ᶠ n:ℕ in atTop,∀ M B a p j:ℕ,
      B≤M→M≤B*B→p.Prime→B<p^j→j≤Nat.log p M→
      2*n^t≤p^(Nat.log p M-Nat.log p B)→
      Real.log (2*((p^(Nat.log p M-Nat.log p B):ℕ):ℝ))≤n→
      ∀ A:Finset ℕ,A⊆Finset.Icc a M→compactGapSafe A a M→
      (Nat.lcmUpto M/Nat.lcmUpto B∣∑ d∈A,Nat.lcmUpto M/d)→
      (∀ S⊆Finset.Icc a M,compactGapSafe S a M→
        (Nat.lcmUpto M/Nat.lcmUpto B∣∑ d∈S,Nat.lcmUpto M/d)→S.card≤A.card)→
      let H:=Finset.Icc a M\A
      let I:=wideBandIndices n t
      let J:=protectedHalfColumns p
      let F:=fun W=>((Finset.Icc 1 (M/p^j/W)).filter (fun s=>s.Coprime p)).biUnion
        (fun s=>((J W).filter (fun q=>p^j*(s*q)∈H)).image (fun q=>p^j*(s*q)))
      (R:ℝ)*((I.biUnion F).card:ℝ)≤(M:ℝ)/(p^j:ℕ) := by
  let D:=R*(t+1)
  have hD:0<D:=by dsimp [D];positivity
  filter_upwards [eventual_variable_prime_hole_density D hD,eventual_fixed_polynomial_band_log t,eventually_ge_atTop (64:ℕ)] with n hn hpoly hn64
  intro M B a p j hB hBsq hp hj hje hQ hlog A hA hg hpass hmax H I J F
  obtain ⟨hgeom,hdis,hI⟩:=wide_band_geometry n t p hn64
  let l:=Nat.log 2 n
  have hl:6≤l:=Nat.le_log_of_pow_le (by decide) (by simpa using hn64)
  have hn0:n≠0:=by omega
  have hlow:2^l≤n:=Nat.pow_log_le_self 2 hn0
  have hhigh:n<2^(l+1):=Nat.lt_pow_succ_log_self (by decide) n
  let Q:=p^(Nat.log p M-Nat.log p B)
  let T:ℝ:=(M:ℝ)/(p^j:ℕ)
  have hT:0≤T:=by positivity
  have hL:0<(l:ℝ)+1:=by positivity
  have hRpos:0<(R:ℝ):=by exact_mod_cast hR
  have hDpos:0<(D:ℝ):=by exact_mod_cast hD
  have hlocal:∀ W∈I,(F W).card≤T/((D:ℝ)*((l:ℝ)+1)):=by
    intro W hw
    let E:Finset ℕ:=((Finset.Icc 1 (M/p^j/W)).filter (fun s=>s.Coprime p))
    have hw1:1<W:=by have :=(hgeom W hw).2.2;omega
    have hw0:0<(W:ℝ):=by exact_mod_cast (show 0<W by omega)
    have hWbig:((l:ℝ)+1)≤Real.log (2*(W:ℝ)):=by
      obtain ⟨e,he,heq⟩:=Finset.mem_image.mp hw
      have he1:6*l≤e:=(Finset.mem_Icc.mp he).1
      rw [←heq,Nat.cast_pow,Nat.cast_ofNat,←pow_succ',Real.log_pow,Nat.cast_succ]
      have hlog2:(1/2:ℝ)≤Real.log 2:=by
        have h:=Real.log_le_sub_one_of_pos (show (0:ℝ)<1/2 by norm_num)
        rw [Real.log_div (by norm_num) (by norm_num),Real.log_one] at h
        linarith
      have heR:(6:ℝ)*l≤e:=by exact_mod_cast he1
      have hlR: (6:ℝ)≤l:=by exact_mod_cast hl
      nlinarith [mul_le_mul_of_nonneg_left hlog2 (show 0≤(e:ℝ)+1 by positivity)]
    have hcol:∀ s∈E,((J W).filter (fun q=>p^j*(s*q)∈H)).card≤(W:ℝ)/((D:ℝ)*Real.log (2*(W:ℝ))):=by
      intro s hs
      let K:=(J W).filter (fun q=>p^j*(s*q)∈H)
      obtain ⟨hsm,hsco⟩:=Finset.mem_filter.mp hs
      have hs0:0<s:=(Finset.mem_Icc.mp hsm).1
      have hz:∀ X⊆K,X.Nonempty→(∑ q∈X,(q:ZMod Q)⁻¹)≠0:=by
        apply high_quotient_actual_omissions_zero_free M B a p j s A K hB hBsq hp hj hje hs0 hsco hA hg hpass hmax
        intro q hq
        obtain ⟨hqJ,hqH⟩:=Finset.mem_filter.mp hq
        obtain ⟨hpr,_,hne,_,_⟩:=protected_half_columns_geometry p W (hgeom W hw).2.2 q hqJ
        exact ⟨hpr.pos,(Nat.coprime_primes hpr hp).2 hne,hqH⟩
      exact hn W Q (hgeom W hw).1 ((Nat.mul_le_mul_left 2 (hgeom W hw).2.1).trans hQ) hlog (hpoly W hw1 (hgeom W hw).2.1) K
        (fun q hq=>by
          obtain ⟨hpr,_,hne,hlo,hhi⟩:=protected_half_columns_geometry p W (hgeom W hw).2.2 q (Finset.mem_filter.mp hq).1
          exact ⟨hpr,hlo,hhi,((Nat.coprime_primes hpr hp).2 hne).pow_right _⟩) hz
    have hE:E.card≤M/p^j/W:=by
      have h:=Finset.card_filter_le (s:=Finset.Icc 1 (M/p^j/W)) (p:=fun s=>s.Coprime p)
      simpa [E,Nat.card_Icc] using h
    have hER:(E.card:ℝ)≤T/W:=by
      have h1:=Nat.mul_div_le (M/p^j) W
      have h2:=Nat.mul_div_le M (p^j)
      have h3:E.card*W*p^j≤M:=by
        have hh:=Nat.mul_le_mul_right W hE
        nlinarith only [Nat.mul_le_mul_right (p^j) hh,Nat.mul_le_mul_right (p^j) h1,h2]
      apply (le_div_iff₀ hw0).2
      change (E.card:ℝ)*W≤(M:ℝ)/(p^j:ℕ)
      apply (le_div_iff₀ (by exact_mod_cast (pow_pos hp.pos j))).2
      exact_mod_cast h3
    have hF:(F W).card≤∑ s∈E,((J W).filter (fun q=>p^j*(s*q)∈H)).card:=by
      exact Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun s hs=>Finset.card_image_le))
    have hFr:((F W).card:ℝ)≤∑ s∈E,(((J W).filter (fun q=>p^j*(s*q)∈H)).card:ℝ):=by exact_mod_cast hF
    have hsum:=Finset.sum_le_sum hcol
    rw [Finset.sum_const,nsmul_eq_mul] at hsum
    refine hFr.trans (hsum.trans ?_)
    have h0:0<Real.log (2*(W:ℝ)):=lt_of_lt_of_le hL hWbig
    calc
      _≤(T/W)*((W:ℝ)/((D:ℝ)*Real.log (2*(W:ℝ)))):=mul_le_mul_of_nonneg_right hER (by positivity)
      _=T/((D:ℝ)*Real.log (2*(W:ℝ))):=by field_simp
      _≤_:=div_le_div_of_nonneg_left hT (by positivity) (mul_le_mul_of_nonneg_left hWbig hDpos.le)
  have htotal:((I.biUnion F).card:ℝ)≤∑ W∈I,((F W).card:ℝ):=by exact_mod_cast Finset.card_biUnion_le
  have hsum:=Finset.sum_le_sum hlocal
  rw [Finset.sum_const,nsmul_eq_mul] at hsum
  have hinj:Function.Injective (fun k:ℕ=>(2^k:ℕ)):=by
    intro x y h
    have hx:=congrArg (Nat.log 2) h
    simpa [Nat.log_pow (by decide:1<2)] using hx
  have hc:I.card≤(t+1)*(l+1):=by
    change (wideBandIndices n t).card≤_
    rw [wideBandIndices,Finset.card_image_of_injective _ hinj,Nat.card_Icc]
    have hb:t*l+1-6*l≤t*l+1:=Nat.sub_le _ _
    exact hb.trans (by nlinarith)
  have hcR:(I.card:ℝ)≤((t:ℝ)+1)*((l:ℝ)+1):=by exact_mod_cast hc
  have hfinal:=htotal.trans (hsum.trans (mul_le_mul_of_nonneg_right hcR (show 0≤T/((D:ℝ)*((l:ℝ)+1)) by positivity)))
  have he:((t:ℝ)+1)*((l:ℝ)+1)*(T/((D:ℝ)*((l:ℝ)+1)))=T/R:=by
    dsimp [D]
    push_cast
    field_simp
  rw [he] at hfinal
  change (R:ℝ)*((I.biUnion F).card:ℝ)≤T
  exact (by simpa [mul_comm] using (le_div_iff₀ hRpos).1 hfinal)
#print axioms eventual_wide_band_omission_count
end Erdos287
