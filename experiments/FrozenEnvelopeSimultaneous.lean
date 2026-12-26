import FrozenEnvelopeEndToEnd
open scoped BigOperators
namespace GreedyPrefixPack
/-- The original envelope survives freezing any compatible choice
on the sparse row support if there is sufficient margin. The resulting
fine approximation preserves all original row values simultaneously.
The spacing and existence of a compatible class are explicit inputs. -/
theorem frozen_rows_interior_fine_bracket {R : Type*} [DecidableEq R] {G : Type*}
    [AddCommGroup G] [DecidableEq G]
    (rows : Finset R) (mark : R→Finset ℕ) (w : R→ℕ→G)
    (U F0 F D : Finset ℕ) (a b N h : ℕ) (v : ℕ→ℕ)
    (ha : 0 < a) (hab : a≤b) (hU : ∀ n∈U,a < n ∧ n < b)
    (hF : F⊆U) (hFi : ∀ n∈F,n+1∉F) (hFh : F.card≤h)
    (hv : StrictMono v)
    (hV : ∀ i < N,ConditionedHoles.allowed F a b (v i) ∧ v i∉D)
    (hcov : ∀ n∈U\(D∪blocked F),∃ i < N,v i=n)
    (hcover : ∀ n,ConditionedHoles.allowed F a b n → n∉D → ∃ i < N,v i=n)
    (hF0 : ∀ d∈F0,∃ p,p.Prime ∧ 7 < p ∧ (d=p ∨ d=2*p))
    (hFsub : F⊆F0∪D) (hD : D⊆rows.biUnion mark)
    (hsep : ∀ r∈rows,∀ u∈mark r,∀ t∈mark r,u < t → u+60*rows.card+2 < t)
    (hw : ∀ r∈rows,∀ n∈Finset.Icc a b,w r n≠0 → n∈D)
    (hFeas : ∃ S⊆(U\(D∪blocked F)),S.card=h-F.card ∧ ∀ n∈S,n+1∉S)
    (x0 : Fin (h-F.card)→ℕ) (hx0 : ConditionedHoles.feasible v N (h-F.card) x0)
    (X Y : Finset ℕ) (hX : X⊆U) (hY : Y⊆U) (hXc : X.card=h) (hYc : Y.card=h)
    (hXi : ∀ n∈X,n+1∉X) (hYi : ∀ n∈Y,n+1∉Y)
    (T : ℚ)
    (hlo : (∑ j∈X,(1:ℚ)/j)+((D.card+F.card:ℕ):ℚ)/a≤(∑ j∈Finset.Icc a b,(1:ℚ)/j)-T)
    (hhi : (∑ j∈Finset.Icc a b,(1:ℚ)/j)-T+((D.card+F.card:ℕ):ℚ)/a≤∑ j∈Y,(1:ℚ)/j) :
    ∃ z : Fin (h-F.card)→ℕ, ConditionedHoles.feasible v N (h-F.card) z ∧
      gapSafe (ConditionedHoles.keep F a b v z) a b ∧
      (∀ r∈rows,(∑ n∈ConditionedHoles.keep F a b v z,w r n)=∑ n∈ConditionedHoles.keep F a b v x0,w r n) ∧
      0≤T-(∑ j∈ConditionedHoles.keep F a b v z,(1:ℚ)/j) ∧
      T-(∑ j∈ConditionedHoles.keep F a b v z,(1:ℚ)/j)≤((60*(rows.card+1):ℕ):ℚ)/((a+1:ℕ):ℚ)^2 := by
  have hstep := ConditionedHoles.frozen_rows_allowed_gap rows mark F0 F D a b N v hv hV hcover hF0 hFsub hD hsep
  obtain ⟨z,hz,hzg,hlo',hhi'⟩ := frozen_interior_fine_bracket U F D a b N h (60*(rows.card+1)) v ha hab hU hF hFi hFh hv hV hcov hstep hFeas X Y hX hY hXc hYc hXi hYi T hlo hhi
  refine ⟨z,hz,hzg,?_,hlo',hhi'⟩
  intro r hr
  exact ConditionedHoles.frozen_rows_preserve F D a b N (h-F.card) v (w r) hV (hw r hr) z x0 hz hx0
#print axioms frozen_rows_interior_fine_bracket
end GreedyPrefixPack
