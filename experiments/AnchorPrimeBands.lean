module
public import AnchorOppositeOmissions
public import Mathlib.NumberTheory.LSeries.WeakPNT
@[expose] public section
namespace Erdos287
open Filter
set_option maxHeartbeats 0
/-- Ordinary weak prime number theorem yields as many disjoint
opposite-parity forbidden pairs as requested in a fixed relative band.
The pair carriers are p and 2q, not necessarily neighboring. -/
theorem eventually_prime_pairs_in_band (R : Nat) :
    ∃ B : Nat, ∀ M : Nat, B  ≤  M →
      ∃ P Q : Fin R → Nat,
      (∀ j, (P j).Prime ∧ (Q j).Prime ∧ 3<Q j ∧ M<3*Q j ∧
        2*P j>M ∧ 7*M<10*P j ∧ P j<2*Q j ∧ 10*(2*Q j)<8*M ∧ (2*Q j-P j)%2=1) ∧
      (∀ j k, j<k → 2*Q j<P k) := by
  classical
  let N : ℝ := 100*(R+1:Nat)
  let l (j : Fin R) : ℝ := (7:ℝ)/10 + (4*(j.val:ℝ)+1)/N
  let u (j : Fin R) : ℝ := (7:ℝ)/10 + (4*(j.val:ℝ)+2)/N
  let v (j : Fin R) : ℝ := (7:ℝ)/10 + (4*(j.val:ℝ)+3)/N
  let w (j : Fin R) : ℝ := (7:ℝ)/10 + (4*(j.val:ℝ)+4)/N
  have hN : 0<N := by positivity
  have hl (j : Fin R) : 0<l j := by dsimp [l]; positivity
  have hv (j : Fin R) : 0<v j := by dsimp [v]; positivity
  have hu (j : Fin R) : l j<u j := by dsimp [l,u]; apply add_lt_add_right; exact (div_lt_div_iff_of_pos_right hN).mpr (by linarith)
  have hw (j : Fin R) : v j<w j := by dsimp [v,w]; apply add_lt_add_right; exact (div_lt_div_iff_of_pos_right hN).mpr (by linarith)
  have hm (j : Fin R) : u j<v j := by dsimp [u,v]; apply add_lt_add_right; exact (div_lt_div_iff_of_pos_right hN).mpr (by linarith)
  have hl7 (j : Fin R) : (7:ℝ)/10<l j := by
    dsimp [l]
    have hh : 0<(4*(j.val:ℝ)+1)/N := by positivity
    linarith
  have hw8 (j : Fin R) : w j<(8:ℝ)/10 := by
    dsimp [w]
    have hj : (j.val:ℝ)<R := by exact_mod_cast j.isLt
    have h : (4*(j.val:ℝ)+4)/N < (1:ℝ)/10 := by
      apply (div_lt_iff₀ hN).mpr
      dsimp [N]
      push_cast
      linarith
    linarith
  have hordered (j k : Fin R) (h : j<k) : w j<l k := by
    dsimp [w,l]
    apply add_lt_add_right
    apply (div_lt_div_iff_of_pos_right hN).mpr
    have hj : (j.val:ℝ)+1  ≤  k.val := by exact_mod_cast (show j.val+1  ≤  k.val from h)
    linarith
  have hband (c d : ℝ) (hc : 0<c) (hcd : c<d) :
      ∀ᶠ M : ℝ in atTop, ∃ p : Nat,p.Prime ∧ c*M<p ∧ (p:ℝ)  ≤  d*M := by
    have hε : 0<d/c-1 := by apply sub_pos.mpr; exact (lt_div_iff₀ hc).mpr (by simpa using hcd)
    filter_upwards [(tendsto_id.const_mul_atTop hc).eventually (Nat.eventually_exists_prime_mem_Ioc hε)] with M ⟨p,hp,h1,h2⟩
    refine ⟨p,hp,h1,?_⟩
    simp only [id_eq] at h1 h2
    convert h2 using 1
    field_simp [ne_of_gt hc]
    ring
  have hAll : ∀ᶠ M : ℝ in atTop, ∀ j : Fin R,
      (∃ p : Nat,p.Prime ∧ l j*M<p ∧ (p:ℝ)  ≤  u j*M) ∧
      (∃ q : Nat,q.Prime ∧ (v j/2)*M<q ∧ (q:ℝ)  ≤  (w j/2)*M) := by
    rw [Filter.eventually_all]
    intro j
    exact (hband (l j) (u j) (hl j) (hu j)).and (hband (v j/2) (w j/2) (by positivity) (by linarith [hw j]))
  have hNat := tendsto_natCast_atTop_atTop.eventually hAll
  rw [eventually_atTop] at hNat
  obtain ⟨B,hB⟩ := hNat
  refine ⟨max B 100,?_⟩
  intro M hM
  have hM100 : 100  ≤  M := le_trans (le_max_right _ _) hM
  have hMpos : (0:ℝ)<M := by exact_mod_cast (show 0<M by omega)
  have hh := hB M (le_trans (le_max_left _ _) hM)
  choose P hP using fun j=>(hh j).1
  choose Q hQ using fun j=>(hh j).2
  refine ⟨P,Q,?_,?_⟩
  · intro j
    obtain ⟨hp,hp1,hp2⟩ := hP j
    obtain ⟨hq,hq1,hq2⟩ := hQ j
    have h7 : (7:ℝ)/10*M<P j := (mul_lt_mul_of_pos_right (hl7 j) hMpos).trans hp1
    have hq7 : (7:ℝ)/10*M<2*(Q j:ℝ) := by
      have hvl : l j<v j := (hu j).trans (hm j)
      have h := mul_lt_mul_of_pos_right ((hl7 j).trans hvl) hMpos
      linarith
    have hq8 : 2*(Q j:ℝ)<(8:ℝ)/10*M := by
      have h := mul_lt_mul_of_pos_right (hw8 j) hMpos
      linarith
    have hpq : (P j:ℝ)<2*(Q j:ℝ) := by
      have h := mul_lt_mul_of_pos_right (hm j) hMpos
      linarith
    have hpbig : 2*P j>M := by exact_mod_cast (show 2*(P j:ℝ)>M by linarith)
    have hqbig : M<3*Q j := by exact_mod_cast (show (M:ℝ)<3*(Q j:ℝ) by linarith)
    have hp7 : 7*M<10*P j := by exact_mod_cast (show 7*(M:ℝ)<10*(P j:ℝ) by linarith)
    have hq8' : 10*(2*Q j)<8*M := by exact_mod_cast (show 10*(2*(Q j:ℝ))<8*(M:ℝ) by linarith)
    have hpq' : P j<2*Q j := by exact_mod_cast hpq
    have hodd : P j%2=1 := by
      have hne : P j≠2 := by omega
      obtain ⟨k,hk⟩ := hp.odd_of_ne_two hne
      omega
    exact ⟨hp,hq,by omega,hqbig,hpbig,hp7,hpq',hq8',by omega⟩
  · intro j k hjk
    have hh := mul_lt_mul_of_pos_right (hordered j k hjk) hMpos
    have h : 2*(Q j:ℝ)<P k := by linarith [(hQ j).2.2,(hP k).2.1]
    exact_mod_cast h
#print axioms eventually_prime_pairs_in_band
end Erdos287
namespace Erdos287
open Filter
/-- For any fixed R, eventually R distinct primes are available in the
last five percent of the denominator interval. -/
theorem eventually_prime_suffix_band (R : Nat) :
    ∃ B : Nat,∀ M : Nat,B ≤ M→∃ P : Fin R→Nat,
      Function.Injective P ∧ (∀ j,(P j).Prime ∧ 19*M<20*P j ∧ P j<M) := by
  classical
  let N : ℝ := 100*(R+1:Nat)
  let l (j : Fin R) : ℝ := (19:ℝ)/20+ (2*(j.val:ℝ)+1)/N
  let u (j : Fin R) : ℝ := (19:ℝ)/20+ (2*(j.val:ℝ)+2)/N
  have hN : 0<N := by positivity
  have hl (j : Fin R) : 0<l j := by dsimp [l];positivity
  have hu (j : Fin R) : l j<u j := by dsimp [l,u];apply add_lt_add_right;exact (div_lt_div_iff_of_pos_right hN).mpr (by linarith)
  have hu1 (j : Fin R) : u j<1 := by
    dsimp [u]
    have hj : (j.val:ℝ)<R := by exact_mod_cast j.isLt
    have h : (2*(j.val:ℝ)+2)/N<(1:ℝ)/20 := by
      apply (div_lt_iff₀ hN).mpr
      dsimp [N];push_cast;linarith
    linarith
  have hl19 (j : Fin R) : (19:ℝ)/20<l j := by
    dsimp [l]
    have h : 0<(2*(j.val:ℝ)+1)/N := by positivity
    linarith
  have hsep (j k : Fin R) (h : j<k) : u j<l k := by
    dsimp [u,l]
    apply add_lt_add_right
    apply (div_lt_div_iff_of_pos_right hN).mpr
    have hj : (j.val:ℝ)+1 ≤ k.val := by exact_mod_cast (show j.val+1 ≤ k.val from h)
    linarith
  have hAll : ∀ᶠ M : ℝ in atTop,∀ j : Fin R,∃ p : Nat,p.Prime ∧ l j*M<p ∧ (p:ℝ) ≤ u j*M := by
    rw [Filter.eventually_all]
    intro j
    have hε : 0<u j/l j-1 := by apply sub_pos.mpr;exact (lt_div_iff₀ (hl j)).mpr (by simpa using hu j)
    filter_upwards [(tendsto_id.const_mul_atTop (hl j)).eventually (Nat.eventually_exists_prime_mem_Ioc hε)] with M ⟨p,hp,h1,h2⟩
    refine ⟨p,hp,h1,?_⟩
    simp only [id_eq] at h2
    convert h2 using 1
    field_simp [ne_of_gt (hl j)]
    ring
  have hNat := tendsto_natCast_atTop_atTop.eventually hAll
  rw [eventually_atTop] at hNat
  obtain ⟨B,hB⟩ := hNat
  refine ⟨max B 1,?_⟩
  intro M hM
  have hMpos : (0:ℝ)<M := by exact_mod_cast (show 0<M by omega)
  choose P hP using hB M (le_trans (le_max_left _ _) hM)
  have hmono : StrictMono P := by
    intro j k hjk
    have hh := mul_lt_mul_of_pos_right (hsep j k hjk) hMpos
    have h : (P j:ℝ)<P k := by linarith [(hP j).2.2,(hP k).2.1]
    exact_mod_cast h
  refine ⟨P,hmono.injective,?_⟩
  intro j
  have h1 := mul_lt_mul_of_pos_right (hl19 j) hMpos
  have h2 := mul_lt_mul_of_pos_right (hu1 j) hMpos
  exact ⟨(hP j).1,by exact_mod_cast (show 19*(M:ℝ)<20*(P j:ℝ) by linarith [(hP j).2.1]),by exact_mod_cast (show (P j:ℝ)<M by linarith [(hP j).2.2])⟩
#print axioms eventually_prime_suffix_band
end Erdos287
