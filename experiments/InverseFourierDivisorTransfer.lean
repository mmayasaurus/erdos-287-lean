import FourierThreshold
import ReciprocalFrequencyProgression
open scoped BigOperators
namespace Erdos287

/-- A low-energy inverse row yields a finite arithmetic-progression
    divisor budget. R bounds divisor counts and U is a chosen
    centered-representative cutoff. The parameter R may be supplied
    by a classical divisor estimate; no estimate is assumed silently. -/
theorem inverse_fourier_divisor_transfer (p:ℕ) [Fact p.Prime]
    (J:Finset ℕ) (H U B R:ℕ) (E:ℝ)
    (hJ:∀ j∈J,0<j ∧ j≤H ∧ j<p)
    (hzero:∀ S⊆J,S.Nonempty→(∑ j∈S,(j:ZMod p)⁻¹)≠0)
    (hsize:2*(p:ℝ)<(2:ℝ)^J.card)
    (hdecay:Real.exp (-2*E)≤1/(2*(p:ℝ)))
    (hE:0≤E)
    (hU:2*E*(p:ℝ)^2≤(U:ℝ)^2*J.card)
    (hB:H*U+p≤B*p)
    (hdiv:∀ t:ZMod p,t≠0→∀ s:ℤ,|s|≤B→
      (J.filter (fun j:ℕ=>(j:ℤ)∣(t.val:ℕ)+(s*p:ℤ))).card≤R) :
    J.card≤2*(2*B+1)*R := by
  classical
  letI : NeZero p := ⟨(Fact.out : Nat.Prime p).ne_zero⟩
  have hp : 0<p := (Fact.out : Nat.Prime p).pos
  have hpq : (0:ℝ)<p := by exact_mod_cast hp
  have hne : J.Nonempty := by
    apply Finset.card_pos.mp
    by_contra! h
    have he:J.card=0 := by omega
    rw [he,pow_zero] at hsize
    have hp1 : (1:ℝ)≤p := by exact_mod_cast (show 1≤p by omega)
    linarith
  obtain ⟨t,ht,hE',hmod⟩ := inverse_low_energy_easy p J H E hJ hzero hsize hdecay
  let a := fun j:ℕ=>(t*(j:ZMod p)⁻¹).valMinAbs
  have hscale : ∑ j∈J,(a j:ℝ)^2≤E*(p:ℝ)^2 := by
    have he : ∑ j∈J,((a j:ℝ)/p)^2=(∑ j∈J,(a j:ℝ)^2)/(p:ℝ)^2 := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl (fun j hj=>by ring)
    change (∑ j∈J,((a j:ℝ)/p)^2)<E at hE'
    rw [he] at hE'
    exact ((div_lt_iff₀ (by positivity)).mp hE').le
  let V := (Finset.Icc (-(B:ℤ)) (B:ℤ)).image (fun s=> (t.val:ℤ)+s*p)
  have htpos : 0<t.val := by
    by_contra! hh
    apply ht
    apply ZMod.val_injective
    rw [ZMod.val_zero]
    omega
  have htlt := t.val_lt
  have hsJ : (0:ℝ)<J.card := by exact_mod_cast Finset.card_pos.mpr hne
  have hsmall (j:ℕ) (hj:j∈J) (hs:(a j:ℝ)^2≤2*(E*(p:ℝ)^2)/J.card) :
      |a j|≤U := by
    have hh := (le_div_iff₀ hsJ).mp hs
    have hsq : (a j:ℝ)^2≤(U:ℝ)^2 := by
      by_contra! hh'
      have hmul := mul_lt_mul_of_pos_right hh' hsJ
      nlinarith [hU]
    have habs : |(a j:ℝ)|≤U := by
      apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
      rwa [sq_abs]
    exact_mod_cast habs
  have hV : ∀ j∈J,(a j:ℝ)^2≤2*(E*(p:ℝ)^2)/J.card→(j:ℤ)*a j∈V := by
    intro j hj hs
    obtain ⟨s,he,hb,hz⟩ := inverse_frequency_progression p t.val j U H (a j)
      hp ⟨htpos,htlt⟩ ⟨(hJ j hj).1,(hJ j hj).2.1⟩ (hsmall j hj hs) (hmod j hj)
    have hb' : |s|≤B := by
      have hh : |s| *(p:ℤ)≤(B:ℤ)*p := hb.trans (by exact_mod_cast hB)
      exact le_of_mul_le_mul_right hh (by exact_mod_cast hp)
    exact Finset.mem_image.mpr ⟨s,Finset.mem_Icc.mpr ⟨(abs_le.mp hb').1,(abs_le.mp hb').2⟩,he.symm⟩
  have hR : ∀ v∈V,(J.filter (fun j:ℕ=>(j:ℤ)∣v)).card≤R := by
    intro v hv
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hv
    exact hdiv t ht s (abs_le.mpr (Finset.mem_Icc.mp hs))
  have hcard : V.card≤2*B+1 := by
    calc
      _≤(Finset.Icc (-(B:ℤ)) (B:ℤ)).card := Finset.card_image_le
      _=_ := by rw [Int.card_Icc]; omega
  exact progression_energy_support J a (E*(p:ℝ)^2) V R (2*B+1)
    (by positivity) hne hscale (fun j hj=>(hJ j hj).1) hV hR hcard

#print axioms inverse_fourier_divisor_transfer
end Erdos287
