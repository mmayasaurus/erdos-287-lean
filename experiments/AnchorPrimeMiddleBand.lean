module
public import AnchorPrimeForbidden
@[expose] public section
namespace Erdos287
open Filter
set_option maxHeartbeats 0
theorem eventually_prime_middle_band (R : Nat) :
    ∃ B : Nat,∀ M : Nat,B  ≤  M→∃ P : Fin R→Nat,
      Function.Injective P ∧ (∀ j,(P j).Prime ∧ 11*M<20*P j ∧ 5*P j<3*M) := by
  classical
  let N : ℝ := 100*(R+1:Nat)
  let l (j : Fin R) : ℝ := (11:ℝ)/20+ (2*(j.val:ℝ)+1)/N
  let u (j : Fin R) : ℝ := (11:ℝ)/20+ (2*(j.val:ℝ)+2)/N
  have hN : 0<N := by positivity
  have hl (j : Fin R) : 0<l j := by dsimp [l];positivity
  have hu (j : Fin R) : l j<u j := by dsimp [l,u];apply add_lt_add_right;exact (div_lt_div_iff_of_pos_right hN).mpr (by linarith)
  have hu1 (j : Fin R) : u j< (3:ℝ)/5 := by
    dsimp [u]
    have hj : (j.val:ℝ)<R := by exact_mod_cast j.isLt
    have h : (2*(j.val:ℝ)+2)/N<(1:ℝ)/20 := by
      apply (div_lt_iff₀ hN).mpr
      dsimp [N];push_cast;linarith
    linarith
  have hl11 (j : Fin R) : (11:ℝ)/20<l j := by
    dsimp [l]
    have h : 0<(2*(j.val:ℝ)+1)/N := by positivity
    linarith
  have hsep (j k : Fin R) (h : j<k) : u j<l k := by
    dsimp [u,l]
    apply add_lt_add_right
    apply (div_lt_div_iff_of_pos_right hN).mpr
    have hj : (j.val:ℝ)+1  ≤  k.val := by exact_mod_cast (show j.val+1  ≤  k.val from h)
    linarith
  have hAll : ∀ᶠ M : ℝ in atTop,∀ j : Fin R,∃ p : Nat,p.Prime ∧ l j*M<p ∧ (p:ℝ)  ≤  u j*M := by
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
  have h1 := mul_lt_mul_of_pos_right (hl11 j) hMpos
  have h2 := mul_lt_mul_of_pos_right (hu1 j) hMpos
  exact ⟨(hP j).1,by exact_mod_cast (show 11*(M:ℝ)<20*(P j:ℝ) by linarith [(hP j).2.1]),by exact_mod_cast (show 5*(P j:ℝ)<3*(M:ℝ) by linarith [(hP j).2.2])⟩
#print axioms eventually_prime_middle_band
end Erdos287
namespace Erdos287
theorem eventually_forbidden_middle (R : Nat) :
    ∃ B : Nat,∀ M : Nat,B ≤ M→∀ xs : List Nat,
      Counterexample xs → (∀ d ∈ xs,d ≤ M) →
      ∃ O : Finset Nat,O.card=R ∧ ∀ p ∈ O,11*M<20*p ∧ 5*p<3*M ∧ p∉xs := by
  classical
  obtain ⟨B,hB⟩ := eventually_prime_middle_band R
  refine ⟨max B 100,?_⟩
  intro M hM xs hx hmax
  have hM100 : 100 ≤ M := le_trans (le_max_right _ _) hM
  obtain ⟨P,hinj,hP⟩ := hB M (le_trans (le_max_left _ _) hM)
  refine ⟨Finset.univ.image P,by simp [Finset.card_image_of_injective _ hinj],?_⟩
  intro p hp
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨hpr,h11,hM'⟩ := hP j
  exact ⟨h11,hM',(prime_or_double_forbidden xs M (P j) hx hmax hpr (by omega) (by omega)).1⟩
#print axioms eventually_forbidden_middle
end Erdos287
