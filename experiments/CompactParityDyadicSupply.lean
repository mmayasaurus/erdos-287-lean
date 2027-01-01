import CompactParitySingleSupply
open scoped BigOperators
namespace Erdos287.CompactPole
set_option maxHeartbeats 0
/-- Two overlapping dyadic-range exception sets cover the
required interval [M/3,M], and their total size is bounded by
the sum of the individual budgets. -/
theorem dyadic_two_band_supply (M h:ℕ) (hM:1000≤M)
    (E₁ E₂ : Finset ℕ)
    (hbudget:150*E₁.card≤M ∧ 150*E₂.card≤M)
    (h₁:∀ n∈Finset.Icc (M/4) (M/2),n∉E₁→∃ p:ℕ,p.Prime∧n<p∧p≤n+h)
    (h₂:∀ n∈Finset.Icc (M/2) M,n∉E₂→∃ p:ℕ,p.Prime∧n<p∧p≤n+h) :
    ∃ E:Finset ℕ,75*E.card≤M∧
      ∀ n∈Finset.Icc (M/3) M,n∉E→∃ p:ℕ,p.Prime∧n<p∧p≤n+h := by
  let E:=E₁∪E₂
  refine ⟨E,?_,?_⟩
  · have hc:=Finset.card_union_le E₁ E₂
    change 75*(E₁∪E₂).card≤M
    obtain ⟨h1,h2⟩:=hbudget
    omega
  · intro n hn hno
    have hn' := Finset.mem_Icc.mp hn
    by_cases hb:n≤M/2
    · exact h₁ n (Finset.mem_Icc.mpr ⟨by omega,hb⟩)
        (fun he=>hno (Finset.mem_union_left _ he))
    · exact h₂ n (Finset.mem_Icc.mpr ⟨by omega,hn'.2⟩)
        (fun he=>hno (Finset.mem_union_right _ he))

#print axioms dyadic_two_band_supply
end Erdos287.CompactPole

namespace Erdos287.CompactPole
open Filter
open scoped Topology
/-- A dyadic-band supply assumption, uniform in X, yields the
one-range supply hypothesis. The two X values are floor(M/4) and
floor(M/2); the hypothesis includes the upper rounding endpoint. -/
theorem eventually_dyadic_supply_edge (theta:ℝ) (htheta:theta<1)
    (supply:∀ᶠ m:ℝ in atTop,∀ M:ℕ,(M:ℝ)=m→
      ∃ h:ℕ,0<h∧(h:ℝ)≤m^theta∧60*h≤M∧
        ∀ X:ℕ,M/4≤X→X≤M/2→
          ∃ E:Finset ℕ,150*E.card≤M∧
            ∀ n∈Finset.Icc X (2*X+1),n∉E→
              ∃ p:ℕ,p.Prime∧n<p∧p≤n+h) :
    ∀ᶠ m:ℝ in atTop,∀ M a:ℕ,(M:ℝ)=m→0<a→2*a≤M→
      ∀ S:Finset ℕ,(∀ d∈S,0<d∧d≤M)→compactGapSafe S a M→gridMass S=1→
        ((M+1:ℕ):ℝ)/((a+1:ℕ):ℝ)≤Real.exp (2-1/(100*m^theta)) := by
  apply eventually_single_supply_edge theta htheta
  filter_upwards [supply,eventually_ge_atTop (1000:ℝ)] with m hs hm
  intro M hme
  have hM:1000≤M:=by rw [←hme] at hm;exact_mod_cast hm
  obtain ⟨h,hh,hmh,hsmall,hp⟩:=hs M hme
  obtain ⟨E₁,hE₁,hp₁⟩:=hp (M/4) (by omega) (by omega)
  obtain ⟨E₂,hE₂,hp₂⟩:=hp (M/2) (by omega) (by omega)
  refine ⟨h,hh,hmh,hsmall,dyadic_two_band_supply M h hM E₁ E₂ ⟨hE₁,hE₂⟩ ?_ ?_⟩
  · intro n hn hno
    have h := Finset.mem_Icc.mp hn
    exact hp₁ n (Finset.mem_Icc.mpr ⟨h.1,by omega⟩) hno
  · intro n hn hno
    have h := Finset.mem_Icc.mp hn
    exact hp₂ n (Finset.mem_Icc.mpr ⟨h.1,by omega⟩) hno

#print axioms eventually_dyadic_supply_edge
end Erdos287.CompactPole
