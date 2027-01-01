import TerminalEntropyPrimeFactor
import XingSignedRowZero
open scoped BigOperators
namespace Erdos287
open Classical
noncomputable section
/-- Chen's exact product count separates distinct row sums. For
a fixed aggregate mass, the number of realizing subsets also
factors into the two row multiplicities. This lets one use the
same decomposition for exact targets, rather than only entropy. -/
def reciprocalMassFiber (U:Finset ℕ) (w:ℕ→ℚ) (z:ℚ):Finset (Finset ℕ):=
  U.powerset.filter (fun S=>∑ n∈S,w n=z)

theorem reciprocal_mass_fiber_factor (U V:Finset ℕ) (w:ℕ→ℚ) (x y:ℚ)
    (hd:Disjoint U V)
    (hr:∀ A⊆U,∀ B⊆U,∀ C⊆V,∀ D⊆V,
      (∑ n∈A,w n)+(∑ n∈C,w n)=(∑ n∈B,w n)+(∑ n∈D,w n) →
        (∑ n∈A,w n)=(∑ n∈B,w n))
    (hx:(reciprocalMassFiber U w x).Nonempty) (hy:(reciprocalMassFiber V w y).Nonempty):
    (reciprocalMassFiber (U∪V) w (x+y)).card=
      (reciprocalMassFiber U w x).card*(reciprocalMassFiber V w y).card := by
  obtain ⟨A,hA⟩:=hx
  obtain ⟨B,hB⟩:=hy
  have hAU:A⊆U:=(Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1)
  have hBV:B⊆V:=(Finset.mem_powerset.mp (Finset.mem_filter.mp hB).1)
  have hAx:∑ n∈A,w n=x:=(Finset.mem_filter.mp hA).2
  have hBy:∑ n∈B,w n=y:=(Finset.mem_filter.mp hB).2
  let f:Finset ℕ×Finset ℕ→Finset ℕ:=fun t=>t.1∪t.2
  let P:=(reciprocalMassFiber U w x)×ˢ(reciprocalMassFiber V w y)
  have hf:reciprocalMassFiber (U∪V) w (x+y)=P.image f:=by
    ext S
    constructor
    · intro hS
      obtain ⟨hSU,hSsum⟩:=Finset.mem_filter.mp hS
      have hSsub:=Finset.mem_powerset.mp hSU
      have hpart:S∩U∪S∩V=S:=by
        ext n
        constructor
        · simp only [Finset.mem_union,Finset.mem_inter];tauto
        · intro hn
          have h:=Finset.mem_union.mp (hSsub hn)
          simp only [Finset.mem_union,Finset.mem_inter]
          tauto
      have hdis:Disjoint (S∩U) (S∩V):=hd.mono Finset.inter_subset_right Finset.inter_subset_right
      have hsum:(∑ n∈S∩U,w n)+(∑ n∈S∩V,w n)=x+y:=by rw [←Finset.sum_union hdis,hpart];exact hSsum
      have hsumU:∑ n∈S∩U,w n=x:=by
        apply (hr (S∩U) Finset.inter_subset_right A hAU (S∩V) Finset.inter_subset_right B hBV _).trans hAx
        rw [hAx,hBy];exact hsum
      have hsumV:∑ n∈S∩V,w n=y:=by linarith
      exact Finset.mem_image.mpr ⟨(S∩U,S∩V),Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,hsumU⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,hsumV⟩⟩,hpart⟩
    · intro hS
      obtain ⟨⟨C,D⟩,hCD,rfl⟩:=Finset.mem_image.mp hS
      obtain ⟨hC,hD⟩:=Finset.mem_product.mp hCD
      obtain ⟨hCU,heC⟩:=Finset.mem_filter.mp hC
      obtain ⟨hDV,heD⟩:=Finset.mem_filter.mp hD
      have hCU':C⊆U:=Finset.mem_powerset.mp hCU
      have hDV':D⊆V:=Finset.mem_powerset.mp hDV
      exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.union_subset_union hCU' hDV'),by dsimp [f];rw [Finset.sum_union (hd.mono hCU' hDV'),heC,heD]⟩
  have hi:Set.InjOn f P:=by
    rintro ⟨A₁,B₁⟩ h1 ⟨A₂,B₂⟩ h2 he
    change A₁∪B₁=A₂∪B₂ at he
    obtain ⟨hA₁,hB₁⟩:=Finset.mem_product.mp h1
    obtain ⟨hA₂,hB₂⟩:=Finset.mem_product.mp h2
    have hA₁':A₁⊆U:=Finset.mem_powerset.mp (Finset.mem_filter.mp hA₁).1
    have hA₂':A₂⊆U:=Finset.mem_powerset.mp (Finset.mem_filter.mp hA₂).1
    have hB₁':B₁⊆V:=Finset.mem_powerset.mp (Finset.mem_filter.mp hB₁).1
    have hB₂':B₂⊆V:=Finset.mem_powerset.mp (Finset.mem_filter.mp hB₂).1
    have recU (A B:Finset ℕ) (ha:A⊆U) (hb:B⊆V):(A∪B)∩U=A:=by
      ext n
      constructor
      · intro hn
        obtain ⟨hn,hu⟩:=Finset.mem_inter.mp hn
        exact (Finset.mem_union.mp hn).resolve_right (fun h=>Finset.disjoint_left.mp hd hu (hb h))
      · intro hn
        exact Finset.mem_inter.mpr ⟨Finset.mem_union_left _ hn,ha hn⟩
    have recV (A B:Finset ℕ) (ha:A⊆U) (hb:B⊆V):(A∪B)∩V=B:=by
      rw [Finset.union_comm]
      ext n
      constructor
      · intro hn
        obtain ⟨hn,hv⟩:=Finset.mem_inter.mp hn
        exact (Finset.mem_union.mp hn).resolve_right (fun h=>Finset.disjoint_left.mp hd (ha h) hv)
      · intro hn
        exact Finset.mem_inter.mpr ⟨Finset.mem_union_left _ hn,hb hn⟩
    exact Prod.ext ((recU _ _ hA₁' hB₁').symm.trans ((congrArg (fun T=>T∩U) he).trans (recU _ _ hA₂' hB₂')))
      ((recV _ _ hA₁' hB₁').symm.trans ((congrArg (fun T=>T∩V) he).trans (recV _ _ hA₂' hB₂')))
  rw [hf,Finset.card_image_of_injOn hi,Finset.card_product]
#print axioms reciprocal_mass_fiber_factor
end
end Erdos287
