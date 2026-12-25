import ResidueTranslationGrowth
open scoped BigOperators Pointwise
section
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
/-- Each difference z=a-b contributes one translated point outside S,
and every outside/inside ordered pair contributes once. -/
theorem growth_average (S : Finset G) :
    ∑ z : G,growth S z = S.card*(Fintype.card G-S.card) := by
  classical
  let P : Finset (G×G) := S ×ˢ Sᶜ
  let f : G×G→G := fun x=>x.2-x.1
  have hc : P.card= S.card*(Fintype.card G-S.card) := by
    simp [P,Finset.card_product,Finset.card_compl]
  have hf (z : G) : (P.filter fun x=>f x=z).card=growth S z := by
    let A := P.filter fun x=>f x=z
    let B := translateSet S z \ S
    have hh : A.image Prod.snd=B := by
      ext b
      constructor
      · intro hb
        obtain ⟨⟨a,c⟩,hac,rfl⟩ := Finset.mem_image.mp hb
        obtain ⟨hp,he⟩ := Finset.mem_filter.mp hac
        obtain ⟨ha,hc⟩ := Finset.mem_product.mp hp
        have hz : c-a=z := he
        have hca : c-z=a := by rw [←hz,sub_sub_cancel]
        exact Finset.mem_sdiff.mpr ⟨(translate_mem S z c).mpr (hca.symm ▸ ha),Finset.mem_compl.mp hc⟩
      · intro hb
        obtain ⟨ht,hn⟩ := Finset.mem_sdiff.mp hb
        refine Finset.mem_image.mpr ⟨(b-z,b),?_,rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨(translate_mem S z b).mp ht,Finset.mem_compl.mpr hn⟩,by simp [f]⟩
    have hi : Set.InjOn (Prod.snd : G×G→G) (↑A : Set (G×G)) := by
      intro a ha b hb he
      have h₁ := (Finset.mem_filter.mp (show a∈A from ha)).2
      have h₂ := (Finset.mem_filter.mp (show b∈A from hb)).2
      change a.2-a.1=z at h₁
      change b.2-b.1=z at h₂
      apply Prod.ext
      · exact sub_right_injective (by rw [←he] at h₂; exact h₁.trans h₂.symm)
      · exact he
    change A.card=B.card
    rw [←hh,Finset.card_image_of_injOn hi]
  rw [←hc,Finset.card_eq_sum_card_fiberwise (t:=Finset.univ) (f:=f) (fun _ _=>Finset.mem_univ _)]
  exact Finset.sum_congr rfl fun z _=>(hf z).symm
#print axioms growth_average
end

section
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
theorem some_growth_large (S : Finset G) :
    ∃ z : G, S.card*(Fintype.card G-S.card)≤Fintype.card G*growth S z := by
  classical
  obtain ⟨z,hz,hmax⟩ := Finset.exists_max_image (Finset.univ : Finset G) (growth S) ⟨0,Finset.mem_univ _⟩
  refine ⟨z,?_⟩
  rw [←growth_average]
  calc
    _ ≤ ∑ _ : G,growth S z := Finset.sum_le_sum fun y hy=>hmax y hy
    _ = _ := by simp
#print axioms some_growth_large
end

section
variable {p : ℕ} [NeZero p]
theorem repeatSum_growth_le (S T : Finset (ZMod p)) (d n : ℕ)
    (h : ∀ z∈T,growth S z≤d) (z : ZMod p) (hz : z∈repeatSum T n) :
    growth S z≤n*d := by
  induction n generalizing z with
  | zero =>
    have he : z=0 := by simpa [repeatSum] using hz
    subst z
    simp [growth,translateSet]
  | succ n ih =>
    rw [repeatSum] at hz
    obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_add.mp hz
    have h₁ := ih a ha
    have h₂ : growth S b≤d := by
      rcases Finset.mem_insert.mp hb with he|hb
      · subst b; simp [growth,translateSet]
      · exact h b hb
    have hh := growth_subadditive S a b
    rw [Nat.succ_mul]
    omega
/-- Exact integer version of the available-generator growth bound. -/
theorem available_growth (hp : p.Prime) (S T : Finset (ZMod p))
    (hz : 0∉T) (hT : T.Nonempty) (n : ℕ) (hn : p≤1+n*T.card) :
    ∃ z∈T,S.card*(p-S.card)≤p*n*growth S z := by
  obtain ⟨z,hzm,hmax⟩ := Finset.exists_max_image T (growth S) hT
  refine ⟨z,hzm,?_⟩
  obtain ⟨a,ha⟩ := some_growth_large S
  have hfull := repeatSum_full hp T hz n hn
  have hga := repeatSum_growth_le S T (growth S z) n (fun b hb=>hmax b hb) a (by rw [hfull]; exact Finset.mem_univ _)
  rw [ZMod.card] at ha
  exact ha.trans (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left p hga)
#print axioms available_growth
end

section
variable {p : ℕ} [NeZero p]
/-- Each available step implies a rigorous multiplicative growth bound on
the enlarged subset-sum set (no logarithms or real approximations). -/
theorem available_growth_step (hp : p.Prime) (S T : Finset (ZMod p))
    (hz : 0∉T) (hT : T.Nonempty) (n : ℕ) (hn : p≤1+n*T.card)
    (hhalf : 2*S.card≤p) :
    ∃ z∈T, (2*n+1)*S.card ≤ 2*n*(S∪translateSet S z).card := by
  obtain ⟨z,hz',hg⟩ := available_growth hp S T hz hT n hn
  have hp0 : 0<p := hp.pos
  have h₁ : S.card*p ≤ 2*(S.card*(p-S.card)) := by
    have ht : p≤2*(p-S.card) := by omega
    calc
      S.card*p ≤ S.card*(2*(p-S.card)) := Nat.mul_le_mul_left _ ht
      _ = _ := by ring
  have h₂ : p*S.card≤p*(2*n*growth S z) := by
    calc
      p*S.card = S.card*p := by ring
      _ ≤ 2*(S.card*(p-S.card)) := h₁
      _ ≤ 2*(p*n*growth S z) := Nat.mul_le_mul_left _ hg
      _ = _ := by ring
  have h₃ : S.card≤2*n*growth S z := Nat.le_of_mul_le_mul_left h₂ hp0
  refine ⟨z,hz',?_⟩
  have hcard : (S∪translateSet S z).card=S.card+growth S z := by
    have hdis : Disjoint S (translateSet S z\S) := Finset.disjoint_left.mpr (fun _ ha hb=>(Finset.mem_sdiff.mp hb).2 ha)
    have he : S∪translateSet S z=S∪(translateSet S z\S) := by ext a; simp
    rw [he,Finset.card_union_of_disjoint hdis]; rfl
  rw [hcard]
  nlinarith
#print axioms available_growth_step
end
