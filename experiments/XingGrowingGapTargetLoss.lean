import XingCofactorBandPNTSites
open scoped BigOperators
namespace Erdos287
open Classical
noncomputable section
/-- For every fixed number of bands, the PNT loss constant can grow
linearly with that number. The pool hypothesis contains all the
sites in the upper half with prime/cofactor products in these bands.
The threshold is allowed to depend on the chosen band count. -/
theorem xing_growing_gap_target_loss (N:ℕ):
    ∃ B:ℕ,∀ M≥B,∀ K Y a:ℕ,∀ A:Finset (Finset ℕ),
      0<a→2*a≤M→(Y:ℝ)≤(M:ℝ)/(8*2^N)→
      (∀ p:ℕ,p.Prime→Y<p→¬p∣K)→
      (∀ T∈A,T⊆Finset.Icc a M∧gapSafe T a M∧(∑ n∈T,(1:ℚ)/n).den∣K)→
      ∃ F⊆Finset.Icc a M,
        (N:ℝ)*(M:ℝ)/32≤(F.card:ℝ)*Real.log M∧
        A.card*2^F.card ≤ (((Finset.Icc a M).powerset).filter (fun T=>gapSafe T a M)).card := by
  let I:=Finset.range N
  let d:=fun i:ℕ=>2^i
  let C:=fun i:ℕ=>Finset.Icc (3*d i) (4*d i)
  let l:=fun i:ℕ=>(3:ℝ)/(16*d i)
  let u:=fun i:ℕ=>(1:ℝ)/(4*d i)
  let H:=8*2^N
  have hdpos:∀ i,0<d i:=fun i=>pow_pos (by decide) _
  have hD:∀ i∈I,d i≤2^N:=by
    intro i hi
    exact Nat.pow_le_pow_right (by decide) (Finset.mem_range.mp hi).le
  have hl:∀ i∈I,(1:ℝ)/H≤l i:=by
    intro i hi
    dsimp [H,l]
    push_cast
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have he:(d i:ℝ)≤2^N:=by exact_mod_cast hD i hi
    linarith
  have hg:∀ i∈I,0<l i∧l i<u i∧u i≤1∧1/(H:ℝ)≤l i:=by
    intro i hi
    have hd':(0:ℝ)<d i:=by exact_mod_cast hdpos i
    have hd1:(1:ℝ)≤d i:=by exact_mod_cast hdpos i
    refine ⟨by dsimp [l];positivity,?_,?_,hl i hi⟩
    · dsimp [l,u]
      apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
      linarith
    · dsimp [u]
      apply (div_le_iff₀ (by positivity)).mpr
      linarith
  have hC:∀ i∈I,∀ j∈C i,0<j∧j≤H:=by
    intro i hi j hj
    obtain ⟨hj1,hj2⟩:=Finset.mem_Icc.mp hj
    have hh:=hD i hi
    have h0:=hdpos i
    dsimp [H]
    omega
  have hSep:∀ i∈I,∀ j∈I,i≠j→u i≤l j∨u j≤l i:=by
    intro i hi j hj hne
    have ht (i j:ℕ) (hh:i<j):u j≤l i:=by
      have he:2*d i≤d j:=by
        dsimp [d]
        rw [←pow_succ']
        exact Nat.pow_le_pow_right (by decide) (by omega)
      have hr:(2:ℝ)*d i≤d j:=by exact_mod_cast he
      dsimp [u,l]
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      linarith
    rcases lt_or_gt_of_ne hne with h|h
    · exact Or.inr (ht i j h)
    · exact Or.inl (ht j i h)
  obtain ⟨B,hB⟩:=xing_cofactor_band_pnt_sites I C l u H (by dsimp [H];positivity) hg hC hSep
  refine ⟨max B 2,?_⟩
  intro M hM K Y a A ha haM hY hK hA
  have hMpos:(0:ℝ)<M:=by have h:2≤M:=(le_max_right _ _).trans hM; positivity
  have hlog:0<Real.log (M:ℝ):=Real.log_pos (by exact_mod_cast (show 1<M by have h:2≤M:=(le_max_right _ _).trans hM;omega))
  have hk:∀ i∈I,∀ p:ℕ,p.Prime→l i*M<p→(p:ℝ)≤u i*M→¬p∣K:=by
    intro i hi p hp hlow hup
    have hy:(Y:ℝ)≤l i*M:=by
      have he:(1:ℝ)/H*M≤l i*M:=mul_le_mul_of_nonneg_right (hl i hi) hMpos.le
      have hy':(Y:ℝ)≤(1:ℝ)/H*M:=by
        dsimp [H]
        push_cast
        convert hY using 1 <;> ring
      exact hy'.trans he
    exact hK p hp (by exact_mod_cast hy.trans_lt hlow)
  have hband:∀ i∈I,∀ p:ℕ,p.Prime→l i*M<p→(p:ℝ)≤u i*M→∀ j∈C i,j*p∈Finset.Icc a M:=by
    intro i hi p hp hlo hup j hj
    obtain ⟨hj1,hj2⟩:=Finset.mem_Icc.mp hj
    have hjl:(3:ℝ)*d i≤j:=by exact_mod_cast hj1
    have hju:(j:ℝ)≤4*d i:=by exact_mod_cast hj2
    have hdl:(0:ℝ)<d i:=by exact_mod_cast hdpos i
    dsimp [l,u] at hlo hup
    have hl':3*(M:ℝ)<16*(d i:ℝ)*p:=by
      have hh:3*(M:ℝ)/(16*d i)<p:=by convert hlo using 1 <;> ring
      have hh' := (div_lt_iff₀ (by positivity : 0<16*(d i:ℝ))).mp hh
      nlinarith
    have hu':(4:ℝ)*d i*p≤M:=by
      have hh: (p:ℝ)≤(M:ℝ)/(4*d i):=by convert hup using 1 <;> ring
      have hh':=(le_div_iff₀ (by positivity : 0<4*(d i:ℝ))).mp hh
      nlinarith
    have hlow:M≤2*(j*p):=by exact_mod_cast (show (M:ℝ)≤2*((j:ℝ)*p) by nlinarith [mul_le_mul_of_nonneg_right hjl (show (0:ℝ)≤p by positivity)])
    have hu:j*p≤M:=by exact_mod_cast (show (j:ℝ)*p≤M by nlinarith [mul_le_mul_of_nonneg_right hju (show (0:ℝ)≤p by positivity)])
    exact Finset.mem_Icc.mpr ⟨by omega,hu⟩
  obtain ⟨F,hF,hcount,hFactor⟩:=hB M ((le_max_left _ _).trans hM) K a hk hband
  have hcoeff:∀ i∈I,(1/16:ℝ)≤(u i-l i)*(C i).card:=by
    intro i hi
    have hcard:(C i).card=d i+1:=by
      dsimp [C];rw [Nat.card_Icc];omega
    have hpos:(0:ℝ)<d i:=by exact_mod_cast hdpos i
    have he:u i-l i=1/(16*(d i:ℝ)):=by
      dsimp [u,l];field_simp;ring
    rw [he,hcard,Nat.cast_add,Nat.cast_one]
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (by positivity : 0<16*(d i:ℝ))).mpr
    linarith
  have hsum:(N:ℝ)/16≤∑ i∈I,(u i-l i)*(C i).card:=by
    have h:=Finset.sum_le_sum hcoeff
    simpa [I,div_eq_mul_inv] using h
  refine ⟨F,hF,?_,xing_log_gap_target_fraction A a M K H F ha hF hFactor hA⟩
  have hh:=mul_le_mul_of_nonneg_right hsum hMpos.le
  linarith
#print axioms xing_growing_gap_target_loss
end
end Erdos287
