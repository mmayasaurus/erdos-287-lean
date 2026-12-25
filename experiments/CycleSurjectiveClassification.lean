import BooleanCycleExact
import Mathlib.Tactic
/-! A surjective binary relation contains a permutation. If any row
has more than two entries, a closed assignment exists when every row
has both projections surjective. -/
def contains2 (R S : Rel2) : Prop := ∀ x y, R x y=true → S x y=true
def fullProj (R : Rel2) : Prop :=
    (∀ x, ∃ y, R x y=true) ∧ (∀ y, ∃ x, R x y=true)
def rich2 (R : Rel2) : Prop := ∃ a b c : Bool×Bool,
    a≠b ∧ a≠c ∧ b≠c ∧ R a.1 a.2=true ∧ R b.1 b.2=true ∧ R c.1 c.2=true
theorem rel_contains_perm (R : Rel2) (h : fullProj R) :
    ∃ b, contains2 (perm2 b) R := by
  have h0 : R false false=true ∨ R false true=true := by
    obtain ⟨y,hy⟩ := h.1 false
    cases y <;> simp_all
  have h1 : R true false=true ∨ R true true=true := by
    obtain ⟨y,hy⟩ := h.1 true
    cases y <;> simp_all
  have h2 : R false false=true ∨ R true false=true := by
    obtain ⟨x,hx⟩ := h.2 false
    cases x <;> simp_all
  have h3 : R false true=true ∨ R true true=true := by
    obtain ⟨x,hx⟩ := h.2 true
    cases x <;> simp_all
  by_cases hf : R false false=true ∧ R true true=true
  · exact ⟨false,by intro x y he; cases x <;> cases y <;> simp_all [perm2]⟩
  · have ht : R false true=true ∧ R true false=true := by tauto
    exact ⟨true,by intro x y he; cases x <;> cases y <;> simp_all [perm2]⟩
theorem compose_contains2 (R S R' S' : Rel2)
    (hR : contains2 R R') (hS : contains2 S S') :
    contains2 (compose2 R S) (compose2 R' S') := by
  intro x y h
  simp only [compose2,Bool.or_eq_true,Bool.and_eq_true] at h ⊢
  rcases h with h|h
  · exact Or.inl ⟨hR _ _ h.1,hS _ _ h.2⟩
  · exact Or.inr ⟨hR _ _ h.1,hS _ _ h.2⟩
theorem path_contains_perm (rs : List Rel2) (h : ∀ R∈rs,fullProj R) :
    ∃ b, contains2 (perm2 b) (path2 rs) := by
  induction rs with
  | nil =>
    exact ⟨false,by intro x y he; cases x <;> cases y <;> simp_all [perm2,path2,identity2]⟩
  | cons R rs ih =>
    obtain ⟨a,ha⟩ := rel_contains_perm R (h R (by simp))
    obtain ⟨b,hb⟩ := ih (by intro S hs; exact h S (by simp [hs]))
    refine ⟨Bool.xor a b,?_⟩
    rw [←compose_perm2]
    exact compose_contains2 _ _ _ _ ha hb
#print axioms path_contains_perm
theorem rich_has_diagonal (R : Rel2) (h : rich2 R) :
    R false false=true ∨ R true true=true := by
  by_contra! hn
  obtain ⟨⟨a1,a2⟩,⟨b1,b2⟩,⟨c1,c2⟩,hab,hac,hbc,ha,hb,hc⟩ := h
  cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;> simp_all
theorem rich_compose_perm (R : Rel2) (b : Bool) (h : rich2 R) :
    rich2 (compose2 R (perm2 b)) := by
  obtain ⟨a,c,d,hac,had,hcd,ha,hc,hd⟩ := h
  have hinj : Function.Injective (fun x : Bool×Bool => (x.1,Bool.xor x.2 b)) := by
    rintro ⟨x,y⟩ ⟨z,w⟩ he
    cases b <;> cases x <;> cases y <;> cases z <;> cases w <;> simp_all
  have hmap (x : Bool×Bool) (hx : R x.1 x.2=true) :
      compose2 R (perm2 b) x.1 (Bool.xor x.2 b)=true := by
    rcases x with ⟨x,y⟩
    cases y <;> cases b <;> simp_all [compose2,perm2]
  exact ⟨_,_,_,fun he=>hac (hinj he),fun he=>had (hinj he),
    fun he=>hcd (hinj he),hmap a ha,hmap c hc,hmap d hd⟩
theorem rich_rel_monotone (R S : Rel2) (h : rich2 R) (hsub : contains2 R S) : rich2 S := by
  obtain ⟨a,b,c,hab,hac,hbc,ha,hb,hc⟩ := h
  exact ⟨a,b,c,hab,hac,hbc,hsub _ _ ha,hsub _ _ hb,hsub _ _ hc⟩
theorem rich_first_cycle (R : Rel2) (rs : List Rel2)
    (hR : rich2 R) (h : ∀ S∈rs,fullProj S) :
    ∃ x, pathWitness (R::rs) x x := by
  obtain ⟨b,hb⟩ := path_contains_perm rs h
  have hr := rich_compose_perm R b hR
  have hr' := rich_rel_monotone _ _ hr (compose_contains2 R _ R _ (by intro x y hx; exact hx) hb)
  have hd := rich_has_diagonal _ hr'
  apply (cycle2_exact (R::rs)).mp
  simpa only [path2,Bool.or_eq_true] using hd
#print axioms rich_first_cycle
theorem compose2_assoc (R S T : Rel2) :
    compose2 (compose2 R S) T=compose2 R (compose2 S T) := by
  funext x y
  simp only [compose2]
  grind
theorem path2_append (a b : List Rel2) :
    path2 (a++b)=compose2 (path2 a) (path2 b) := by
  induction a with
  | nil =>
    funext x y
    cases x <;> simp [path2,compose2,identity2]
  | cons R rs ih =>
    simp only [List.cons_append,path2,ih,compose2_assoc]
theorem cycle_rotate (R S : Rel2) :
    (∃ x, compose2 R S x x=true) ↔ (∃ y, compose2 S R y y=true) := by
  constructor <;> rintro ⟨x,h⟩ <;> simp only [compose2,Bool.or_eq_true,Bool.and_eq_true] at h
  all_goals
    rcases h with h|h
    · refine ⟨false,?_⟩
      cases x <;> simp_all [compose2]
    · refine ⟨true,?_⟩
      cases x <;> simp_all [compose2]
theorem cycleWitness_iff_diag (rs : List Rel2) :
    (∃ x,pathWitness rs x x) ↔ ∃ x,path2 rs x x=true := by
  simp only [path2_exact]
theorem rich_anywhere_cycle (L R : List Rel2) (S : Rel2)
    (hs : rich2 S) (hL : ∀ T∈L,fullProj T) (hR : ∀ T∈R,fullProj T) :
    ∃ x,pathWitness (L++S::R) x x := by
  have h : ∀ T∈R++L,fullProj T := by
    intro T ht
    rcases List.mem_append.mp ht with h|h
    · exact hR T h
    · exact hL T h
  have hw := rich_first_cycle S (R++L) hs h
  rw [cycleWitness_iff_diag] at hw ⊢
  have hsplit : S::(R++L) = (S::R)++L := rfl
  rw [hsplit,path2_append] at hw
  rw [path2_append]
  exact (cycle_rotate _ _).mp hw
#print axioms rich_anywhere_cycle
theorem no_rich_perm (R : Rel2) (h : fullProj R) (hn : ¬rich2 R) :
    ∃ b, R=perm2 b := by
  obtain ⟨b,hb⟩ := rel_contains_perm R h
  refine ⟨b,?_⟩
  funext x y
  by_contra hne
  have hp : perm2 b x y=false := by
    cases hh : perm2 b x y
    · rfl
    · exact False.elim (hne ((hb x y hh).trans hh.symm))
  have hr : R x y=true := by
    cases hh : R x y
    · exact False.elim (hne (hh.trans hp.symm))
    · rfl
  apply hn
  cases b
  · have h0 : R false false=true := hb false false rfl
    have h1 : R true true=true := hb true true rfl
    refine ⟨(false,false),(true,true),(x,y),by decide,?_,?_,h0,h1,hr⟩
    · intro he
      have := congrArg (fun xy:Bool×Bool => perm2 false xy.1 xy.2) he
      cases x <;> cases y <;> simp_all [perm2]
    · intro he
      have := congrArg (fun xy:Bool×Bool => perm2 false xy.1 xy.2) he
      cases x <;> cases y <;> simp_all [perm2]
  · have h0 : R false true=true := hb false true rfl
    have h1 : R true false=true := hb true false rfl
    refine ⟨(false,true),(true,false),(x,y),by decide,?_,?_,h0,h1,hr⟩
    · intro he
      have := congrArg (fun xy:Bool×Bool => perm2 true xy.1 xy.2) he
      cases x <;> cases y <;> simp_all [perm2]
    · intro he
      have := congrArg (fun xy:Bool×Bool => perm2 true xy.1 xy.2) he
      cases x <;> cases y <;> simp_all [perm2]
theorem all_nonrich_perms (rs : List Rel2) (h : ∀ R∈rs, fullProj R ∧ ¬rich2 R) :
    ∃ bs : List Bool, rs=bs.map perm2 := by
  induction rs with
  | nil => exact ⟨[],rfl⟩
  | cons R rs ih =>
    have hr := h R (by simp)
    obtain ⟨b,hb⟩ := no_rich_perm R hr.1 hr.2
    obtain ⟨bs,hbs⟩ := ih (by intro S hs; exact h S (by simp [hs]))
    exact ⟨b::bs,by simp [hb,hbs]⟩
theorem failed_surjective_cycle_odd (rs : List Rel2)
    (h : ∀ R∈rs,fullProj R) (hfail : ¬∃ x,pathWitness rs x x) :
    ∃ bs : List Bool,rs=bs.map perm2 ∧ bs.foldr Bool.xor false=true := by
  have hnone : ∀ R∈rs,fullProj R ∧ ¬rich2 R := by
    intro R hr
    refine ⟨h R hr,?_⟩
    intro hRich
    obtain ⟨L,T,he⟩ := List.append_of_mem hr
    apply hfail
    rw [he]
    apply rich_anywhere_cycle L T R hRich
    · intro S hs
      apply h S
      rw [he]
      exact List.mem_append_left _ hs
    · intro S hs
      apply h S
      rw [he]
      exact List.mem_append_right _ (List.mem_cons_of_mem _ hs)
  obtain ⟨bs,hbs⟩ := all_nonrich_perms rs hnone
  refine ⟨bs,hbs,?_⟩
  rw [hbs,parity_cycle_exact] at hfail
  cases hh : bs.foldr Bool.xor false <;> simp_all
#print axioms failed_surjective_cycle_odd
