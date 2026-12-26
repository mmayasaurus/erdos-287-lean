import ForcedRowTargetTransfer
open scoped BigOperators
namespace Erdos287

/-- A quota on optional sites sharpens the exact next-multiple test.
Use the cheapest permitted weight for the lower bound, and the
largest for the upper bound. -/
theorem forced_row_quota_target (p D lo hi m M:ℕ) (F U S:Finset ℕ)
    (hp:0<p) (hF:F⊆S) (hS:S⊆F∪U)
    (hlo:lo≤(S\F).card) (hhi:(S\F).card≤hi)
    (hweights:∀ c∈U,m≤D/c ∧ D/c≤M)
    (hpass:p∣∑ c∈S,D/c)
    (hbad:((∑ c∈F,D/c)+lo*m+p-1)/p>
      ((∑ c∈F,D/c)+hi*M)/p) : False := by
  classical
  have hpart:F∪(S\F)=S:=by
    ext c
    simp only [Finset.mem_union,Finset.mem_sdiff]
    constructor
    · tauto
    · intro h
      by_cases hf:c∈F
      · exact Or.inl hf
      · exact Or.inr ⟨h,hf⟩
  have hd:Disjoint F (S\F):=Finset.disjoint_left.mpr (fun c hc h=> (Finset.mem_sdiff.mp h).2 hc)
  have hsub:S\F⊆U:=fun c hc=>(Finset.mem_union.mp (hS (Finset.mem_sdiff.mp hc).1)).resolve_left (Finset.mem_sdiff.mp hc).2
  have hmin:lo*m≤∑ c∈S\F,D/c:=by
    calc
      _≤(S\F).card*m:=Nat.mul_le_mul_right _ hlo
      _=∑ c∈S\F,m:=by simp
      _≤_:=Finset.sum_le_sum (fun c hc=>(hweights c (hsub hc)).1)
  have hmax:(∑ c∈S\F,D/c)≤hi*M:=by
    calc
      _≤∑ c∈S\F,M:=Finset.sum_le_sum (fun c hc=>(hweights c (hsub hc)).2)
      _=(S\F).card*M:=by simp
      _≤_:=Nat.mul_le_mul_right _ hhi
  rw [←hpart,Finset.sum_union hd] at hpass
  have h:=forced_row_target_interval p (∑ c∈F,D/c) (lo*m) (hi*M) (∑ c∈S\F,D/c) hp hmin hmax hpass
  omega

theorem quota_fixture (S:Finset ℕ) (hF:({1,3}:Finset ℕ)⊆S)
    (hS:S⊆{1,3,5}) (hsize:(S\{1,3}).card=1)
    (hpass:11∣∑ c∈S,60/c) : False := by
  apply forced_row_quota_target 11 60 1 1 12 12 {1,3} {5} S (by decide) hF
    (by simpa using hS) (by rw [hsize]) (by rw [hsize]) (by decide +kernel) hpass
    (by decide +kernel)
#print axioms forced_row_quota_target
#print axioms quota_fixture
end Erdos287
