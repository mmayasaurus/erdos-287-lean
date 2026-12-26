import TerminalBandDensityBudget
import ShortPoolForcedOmission
open scoped BigOperators
namespace Erdos287

/-- A finite uniform band-count contradiction uses the actual
endpoint pool to quantify prime exceptions. It eliminates every
passing gap-safe mask under its stated contact-supply hypothesis. -/
theorem actual_band_contact_count (A P C:Finset ℕ) (a M L U D B K:ℕ)
    (l r:ℕ→ℕ)
    (hL:0<L) (ha:0<a) (hA:A⊆Finset.Icc a M) (hg:gapSafe A a M)
    (hP:∀ p∈P,p.Prime ∧ L≤p ∧ p≤U ∧ p≤M ∧ M<p*p)
    (hD:0<D) (hJ:∀ c∈Finset.Icc ((a+U-1)/U) (M/L),0<c ∧ c∣D)
    (hsize:∑ c∈Finset.Icc ((a+U-1)/U) (M/L),D/c<L^(B+1))
    (hC:∀ d∈C,a≤d ∧ d<M ∧ l d∈P ∧ r d∈P ∧ l d∣d ∧ r d∣d+1)
    (hl:∀ p∈P,(C.filter (fun i=>l i=p)).card≤K)
    (hr:∀ p∈P,(C.filter (fun i=>r i=p)).card≤K)
    (hlarge:2*K*((subsetValues (Finset.Icc ((a+U-1)/U) (M/L)) (fun c=>(1:ℚ)/c)).card-1)*B<C.card)
    (hpass:∀ p∈P,(∑ n∈A,Nat.lcmUpto M/n)%p=0) : False := by
  obtain ⟨d,hd,hexl,hexr⟩:=terminal_pool_contact_count (Finset.Icc ((a+U-1)/U) (M/L)) P C
    D L B K l r hD hJ (fun p hp=>⟨(hP p hp).1,(hP p hp).2.1⟩) hsize hl hr hlarge
  obtain ⟨had,hdM,hlP,hrP,hld,hrd⟩:=hC d hd
  have h1:=hP (l d) hlP
  have h2:=hP (r d) hrP
  exact actual_band_contact A P a M L U D (l d) (r d) d h1.1 h2.1 hlP hrP
    h1.2.2.2.1 h2.2.2.2.1 h1.2.2.2.2 h2.2.2.2.2 hL h1.2.1 h2.2.1 h1.2.2.1 h2.2.2.1
    ha hA hg had hdM hD (fun c hc=>(hJ c hc).2) (hpass _ hlP) (hpass _ hrP) hld hrd hexl hexr
#print axioms actual_band_contact_count
end Erdos287
