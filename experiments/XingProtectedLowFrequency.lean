import XingLowFrequencyEnergy
import XingProtectedPoolCard
open Filter
open scoped Topology BigOperators
namespace Erdos287
open Classical
noncomputable local instance (p : Prop) : Decidable p := Classical.propDecidable p
set_option maxHeartbeats 500000

/-- Low-frequency energy extends below the high-frequency cutoff,
at the same smoothness threshold. -/
theorem xing_protected_low_frequency (h y J:ℕ) (hh:64≤h) (B:Finset ℕ) (f:ℤ)
    (hB:B.card≤2^(5*h/2))
    (hf:(2:ℤ)^(7*h/4)≤f) (hfL:2*f≤(2:ℤ)^(3*h-1))
    (hpool:2^(3*h-3*h/32)≤((Finset.Icc (2^(3*h-1)) (2^(3*h))).filter
        fun n=>0<n∧n∣xingOddLCM (2^y)∧∀ q j:ℕ,q.Prime→0<j→j≤J→n-1≠j*q∧n+1≠j*q).card) :
    (2:ℚ)^(h/3)≤∑ n∈((Finset.Icc (2^(3*h-1)) (2^(3*h))).filter
        fun n=>0<n∧n∣xingOddLCM (2^y)∧∀ q j:ℕ,q.Prime→0<j→j≤J→n-1≠j*q∧n+1≠j*q)\B,
      ((2:ℚ)*(xingDist f n).toNat/n)^2 := by
  let S:Finset ℕ:=(Finset.Icc (2^(3*h-1)) (2^(3*h))).filter
        fun n=>0<n∧n∣xingOddLCM (2^y)∧∀ q j:ℕ,q.Prime→0<j→j≤J→n-1≠j*q∧n+1≠j*q
  let a:=3*h-3*h/32-1
  let b:=7*h/4
  have ha:2^a≤(S\B).card:=by
    have he:(2:ℕ)^(3*h-3*h/32)=2^a*2:=by
      dsimp [a]
      conv_lhs=>rw [show 3*h-3*h/32=3*h-3*h/32-1+1 by omega,pow_add,pow_one]
    have hba:(2:ℕ)^(5*h/2)≤2^a:=Nat.pow_le_pow_right (by decide) (by dsimp [a];omega)
    have hcard:=Finset.card_le_card (Finset.sdiff_subset (s:=S) (t:=B))
    have hsplit:=Finset.card_sdiff_add_card_inter S B
    have hi:(S∩B).card≤B.card:=Finset.card_le_card Finset.inter_subset_right
    change 2^(3*h-3*h/32)≤S.card at hpool
    omega
  have haQ:(2:ℚ)^a≤(S\B).card:=by exact_mod_cast ha
  have hf0:0≤f:=le_trans (by positivity) hf
  have hbN:(2:ℕ)^b≤f.toNat:=by
    dsimp [b]
    exact_mod_cast (show (2:ℤ)^(7*h/4)≤(f.toNat:ℤ) by simpa [Int.toNat_of_nonneg hf0] using hf)
  have hbQ:(2:ℚ)^b≤f.toNat:=by exact_mod_cast hbN
  have hl:=xing_low_frequency_energy S B (2^(3*h-1)) (2^(3*h)) f hf0
    (by exact_mod_cast hfL) (by positivity) (fun n hn=>by
      obtain ⟨hm,hp,_⟩:=Finset.mem_filter.mp hn
      exact ⟨hp,(Finset.mem_Icc.mp hm).1,(Finset.mem_Icc.mp hm).2⟩)
  push_cast at hl
  have hm:(2:ℚ)^a*((2:ℚ)*(2:ℚ)^b/(2:ℚ)^(3*h))^2≤
      ((S\B).card:ℚ)*((2:ℚ)*f.toNat/(2:ℚ)^(3*h))^2 := by
    apply mul_le_mul haQ
    · apply pow_le_pow_left₀ (by positivity)
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hbQ (by norm_num)) (by positivity)
    · positivity
    · positivity
  have he:h/3+6*h≤a+2*(b+1):=by dsimp [a,b];omega
  have hmul:(2:ℚ)^(h/3)*((2:ℚ)^(3*h))^2≤(2:ℚ)^a*((2:ℚ)*(2:ℚ)^b)^2:=by
    calc
      _=(2:ℚ)^(h/3+6*h):=by rw [←pow_mul,←pow_add];congr 1;omega
      _≤(2:ℚ)^(a+2*(b+1)):=pow_le_pow_right₀ (by norm_num) he
      _=_:=by rw [pow_add,show 2*(b+1)=(b+1)*2 by omega,pow_mul,pow_succ];ring
  have hE:(2:ℚ)^(h/3)≤(2:ℚ)^a*((2:ℚ)*(2:ℚ)^b/(2:ℚ)^(3*h))^2:=by
    rw [div_pow,←mul_div_assoc]
    apply (le_div_iff₀ (by positivity)).mpr
    exact hmul
  exact hE.trans (hm.trans hl)

#print axioms xing_protected_low_frequency
end Erdos287
