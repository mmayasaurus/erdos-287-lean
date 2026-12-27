import PrimeDivisorLogBudget
import LogFourierBudget
import TargetRoundedFourierBudget
open scoped BigOperators
namespace Erdos287

/-- Full target coverage in a pool of distinct large prime cofactors:
the Fourier divisor bound needs only log((H+2)p)/log L,
not the total divisor-count upper bound. -/
theorem prime_pool_target_budget (p:ℕ) [NeZero p]
    (J:Finset ℕ) (w:ℕ→ZMod p) (L H R:ℕ)
    (hL:1<L) (hH:H≤p)
    (hJ:∀ j∈J,j.Prime ∧ L≤j ∧ j≤H ∧ (j:ZMod p)*w j=1)
    (hR:Real.log ((H+2)*p:ℕ)<((R:ℝ)+1)*Real.log L)
    (r:ZMod p) (hmiss:∀ S⊆J,(∑ j∈S,w j)≠r) :
    (J.card:ℝ)<2*Real.log (2*(p:ℝ)) ∨
    (J.card:ℝ)≤28*R ∨
    (J.card:ℝ)^3≤128*(R:ℝ)^2*(H:ℝ)^2*Real.log (2*(p:ℝ)) := by
  classical
  by_cases hn : (J.card:ℝ)<2*Real.log (2*(p:ℝ))
  · exact Or.inl hn
  right
  have hp : 0<p := Nat.pos_of_ne_zero (NeZero.ne p)
  obtain ⟨hs,hd,he⟩ := log_fourier_threshold p J.card hp (le_of_not_gt hn)
  apply target_rounded_fourier_budget p J w H R (Real.log (2*(p:ℝ)))
    (fun j hj=>⟨(hJ j hj).1.pos,(hJ j hj).2.2⟩) r hmiss hs hd he hH
  intro t ht s hsb
  have hpR : (0:ℝ)<p := by exact_mod_cast hp
  have hNc : (0:ℝ)<J.card := by
    have hlog := Real.log_pos (show (1:ℝ)<2*(p:ℝ) by
      have hp1 : (1:ℝ)≤p := by exact_mod_cast (show 1≤p by omega)
      linarith)
    linarith
  let x := Real.sqrt (2 * Real.log (2*(p:ℝ))/J.card)
  have hx : x≤1 := by
    apply (Real.sqrt_le_iff).2
    constructor
    · norm_num
    · rw [one_pow]
      apply (div_le_iff₀ hNc).2
      simpa using (le_of_not_gt hn)
  have hU : Nat.ceil ((p:ℝ)*x)≤p := Nat.ceil_le.mpr (by nlinarith)
  have hB : Nat.ceil ((H:ℝ)*(Nat.ceil ((p:ℝ)*x):ℝ)/p)≤H := by
    apply Nat.ceil_le.mpr
    apply (div_le_iff₀ hpR).2
    have hh : (Nat.ceil ((p:ℝ)*x):ℝ)≤p := by exact_mod_cast hU
    exact mul_le_mul_of_nonneg_left hh (by positivity)
  have habs : |s|≤(H:ℤ)+1 := by
    change |s|≤(Nat.ceil ((H:ℝ)*(Nat.ceil ((p:ℝ)*x):ℝ)/p)+1:ℕ) at hsb
    exact hsb.trans (by exact_mod_cast Nat.add_le_add_right hB 1)
  let v : ℤ := (t.val:ℤ)+s*p
  have hval : (t.val:ℤ)<p := by exact_mod_cast t.val_lt
  have hv0 : v≠0 := by
    intro hv
    apply ht
    have hcast := congrArg (fun z:ℤ=>(z:ZMod p)) hv
    simpa [v,ZMod.natCast_zmod_val] using hcast
  have hvbound : |v|≤((H+2)*p:ℕ) := by
    calc
      |v|≤|(t.val:ℤ)|+|s*p| := abs_add_le _ _
      _≤((H+2)*p:ℕ) := by
        rw [abs_mul,abs_of_nonneg (show (0:ℤ)≤p by positivity),
          abs_of_nonneg (show (0:ℤ)≤t.val by positivity)]
        push_cast
        have hh := mul_le_mul_of_nonneg_right habs (show (0:ℤ)≤p by positivity)
        linarith
  have hnat : v.natAbs≤(H+2)*p := by
    apply Int.ofNat_le.mp
    rw [Int.natCast_natAbs]
    exact hvbound
  have hpos : 0<v.natAbs := Int.natAbs_pos.mpr hv0
  let T:=J.filter (fun j:ℕ=>(j:ℤ)∣v)
  have hcount:=prime_divisor_log_budget T L v.natAbs hL hpos (by
    intro j hj
    obtain ⟨hjJ,hjd⟩:=Finset.mem_filter.mp hj
    exact ⟨(hJ j hjJ).1,(hJ j hjJ).2.1,
      Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hjd)⟩)
  have hlog:=Real.strictMonoOn_log.monotoneOn
    (show (v.natAbs:ℝ)∈Set.Ioi 0 by change (0:ℝ)<v.natAbs; exact_mod_cast hpos)
    (show (((H+2)*p:ℕ):ℝ)∈Set.Ioi 0 by change (0:ℝ)<((H+2)*p:ℕ); positivity)
    (by exact_mod_cast hnat : (v.natAbs:ℝ)≤((H+2)*p:ℕ))
  have hLpos:0<Real.log L:=Real.log_pos (by exact_mod_cast hL)
  have hh:(T.card:ℝ)<(R:ℝ)+1 := (lt_of_mul_lt_mul_right ((hcount.trans hlog).trans_lt hR) hLpos.le)
  exact Nat.lt_succ_iff.mp (by exact_mod_cast hh)

#print axioms prime_pool_target_budget
end Erdos287
