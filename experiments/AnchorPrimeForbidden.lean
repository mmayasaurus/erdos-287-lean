module
public import AnchorPrimeBands
public import Window
@[expose] public section
namespace Erdos287
set_option maxHeartbeats 0
theorem prime_or_double_forbidden (xs : List Nat) (M p : Nat)
    (h : Counterexample xs) (hmax : ∀ d ∈ xs,d ≤ M) (hp : p.Prime)
    (hb : M<3*p) (hp3 : 3<p) : p∉xs ∧ 2*p∉xs := by
  have hpos : ∀ d ∈ xs,0<d := fun d hd=>by have := h.2.1 d hd;omega
  have ha := absent_of_bounded_multiples p 0 2 2 xs hp.one_lt
    (by intro r hr hr1 hr2; rcases (Nat.dvd_prime hp).mp hr with e|e <;> omega)
    (smallGaps_nodup _ h.2.2.1) hpos h.2.2.2
    (by intro d hd; have := hmax d hd; simp;omega) (by decide) (by change 3<p;exact hp3)
  exact ⟨fun hm=>ha p hm (by simp),fun hm=>ha (2*p) hm (by simp)⟩
/-- Construct the finite set of disjoint forbidden pairs satisfying all
combinatorial inputs, from the unconditional prime-band theorem. -/
theorem eventually_forbidden_blocks (R : Nat) :
    ∃ B : Nat,∀ M : Nat,B ≤ M→∀ xs : List Nat,
      Counterexample xs → (∀ d ∈ xs,d ≤ M) →
      ∃ S : Finset (Nat×Nat),S.card=R ∧
      (∀ u ∈ S, 7*M<10*u.1 ∧ u.1<u.2 ∧ 10*u.2<8*M ∧
        (u.2-u.1)%2=1 ∧ u.1∉xs ∧ u.2∉xs) ∧
      (∀ u ∈ S,∀ v ∈ S,u≠v → u.2 ≤ v.1 ∨ v.2 ≤ u.1) := by
  classical
  obtain ⟨B,hB⟩ := eventually_prime_pairs_in_band R
  refine ⟨max B 100,?_⟩
  intro M hM xs hx hmax
  have hM100 : 100 ≤ M := le_trans (le_max_right _ _) hM
  obtain ⟨P,Q,hPQ,hsep⟩ := hB M (le_trans (le_max_left _ _) hM)
  let f : Fin R → Nat×Nat := fun j=>(P j,2*Q j)
  let S := Finset.univ.image f
  have hmono : StrictMono P := by
    intro j k h
    exact (hPQ j).2.2.2.2.2.2.1.trans (hsep j k h)
  have hinj : Function.Injective f := by
    intro j k hh
    apply hmono.injective
    exact congrArg Prod.fst hh
  refine ⟨S,?_,?_,?_⟩
  · simp [S,Finset.card_image_of_injective _ hinj]
  · intro u hu
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨hp,hq,hqp,hqb,hpb,hp7,hpq,hq8,hpar⟩ := hPQ j
    have hpno := (prime_or_double_forbidden xs M (P j) hx hmax hp (by omega) (by omega)).1
    have hqno := (prime_or_double_forbidden xs M (Q j) hx hmax hq hqb hqp).2
    exact ⟨hp7,hpq,hq8,hpar,hpno,hqno⟩
  · intro u hu v hv hne
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hv
    have hjk : j≠k := by intro he; exact hne (congrArg f he)
    rcases lt_or_gt_of_ne hjk with hh|hh
    · exact Or.inl (hsep j k hh).le
    · exact Or.inr (hsep k j hh).le

theorem eventually_forbidden_suffix (R : Nat) :
    ∃ B : Nat,∀ M : Nat,B ≤ M→∀ xs : List Nat,
      Counterexample xs → (∀ d ∈ xs,d ≤ M) →
      ∃ O : Finset Nat,O.card=R ∧ ∀ p ∈ O,19*M<20*p ∧ p<M ∧ p∉xs := by
  classical
  obtain ⟨B,hB⟩ := eventually_prime_suffix_band R
  refine ⟨max B 100,?_⟩
  intro M hM xs hx hmax
  have hM100 : 100 ≤ M := le_trans (le_max_right _ _) hM
  obtain ⟨P,hinj,hP⟩ := hB M (le_trans (le_max_left _ _) hM)
  refine ⟨Finset.univ.image P,by simp [Finset.card_image_of_injective _ hinj],?_⟩
  intro p hp
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨hpr,h19,hM'⟩ := hP j
  exact ⟨h19,hM',(prime_or_double_forbidden xs M (P j) hx hmax hpr (by omega) (by omega)).1⟩
#print axioms prime_or_double_forbidden
#print axioms eventually_forbidden_blocks
#print axioms eventually_forbidden_suffix
end Erdos287
