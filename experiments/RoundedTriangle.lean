import RoundedCompensation
import Mathlib.Tactic
open scoped BigOperators
namespace RoundedTriangle
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def holes : Finset ℕ := {114,143,187,221}
def B := (Finset.Icc 81 222)\holes
def slack : ℚ := 1-∑ n∈B, (1:ℚ)/n
theorem exact_slack : ((1:ℚ)/143+1/187+1/221)/2 < slack ∧ slack<2/222 := by decide +kernel
theorem price_cannot_exclude (a b c : ℚ)
    (hab : a+b≤1/143) (hac : a+c≤1/187) (hbc : b+c≤1/221) :
    a+b+c<slack := by linarith [exact_slack.1]
theorem two_sites_required (T : Finset ℕ) (hT : T⊆holes)
    (h1 : ∃ n∈T,11∣n) (h2 : ∃ n∈T,13∣n) (h3 : ∃ n∈T,17∣n) : 2≤T.card := by
  by_contra! h
  obtain ⟨a,ha,ha11⟩ := h1
  obtain ⟨b,hb,hb13⟩ := h2
  obtain ⟨c,hc,hc17⟩ := h3
  have he (x y : ℕ) (hx : x∈T) (hy : y∈T) : x=y := by
    by_contra hne
    have hsub : ({x,y}:Finset ℕ)⊆T := by intro z hz; simp only [Finset.mem_insert,Finset.mem_singleton] at hz; rcases hz with rfl|rfl; exact hx; exact hy
    have hh := Finset.card_le_card hsub
    rw [Finset.card_pair hne] at hh
    omega
  have ab := he a b ha hb
  have ac := he a c ha hc
  rw [←ab] at hb13
  rw [←ac] at hc17
  have hhole := hT ha
  have hbad : ∀ n∈holes,¬(11∣n ∧ 13∣n ∧ 17∣n) := by decide +kernel
  exact hbad a hhole ⟨ha11,hb13,hc17⟩
theorem rounded_triangle_reject (T : Finset ℕ) (hT : T⊆holes)
    (h1 : ∃ n∈T,11∣n) (h2 : ∃ n∈T,13∣n) (h3 : ∃ n∈T,17∣n) :
    1<(∑ n∈B,(1:ℚ)/n)+∑ n∈T,(1:ℚ)/n := by
  have hc := two_sites_required T hT h1 h2 h3
  have hm : ∀ n∈T,(1:ℚ)/222≤1/n := by
    intro n hn
    have h := hT hn
    have hp : ∀ n∈holes,0<n ∧ n≤222 := by decide +kernel
    obtain ⟨hpos,hmax⟩ := hp n h
    apply (div_le_div_iff₀ (by norm_num) (by positivity)).2
    simpa using (show (n:ℚ)≤222 by exact_mod_cast hmax)
  have hb : ((T.card:ℚ)*(1/222))≤∑ n∈T,(1:ℚ)/n := by
    simpa [nsmul_eq_mul] using Finset.sum_le_sum hm
  have hcard : (2:ℚ)≤T.card := by exact_mod_cast hc
  have hlow := mul_le_mul_of_nonneg_right hcard (by norm_num : (0:ℚ)≤1/222)
  have hx := exact_slack.2
  unfold slack at hx
  linarith [hx]
#print axioms exact_slack
#print axioms rounded_triangle_reject
end RoundedTriangle
