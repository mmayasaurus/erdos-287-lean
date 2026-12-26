import FrozenGreedyEnvelope
open scoped BigOperators
namespace GreedyPrefixPack
/-- Reflection in a strictly larger endpoint converts suffix
dominance to the already verified earliest greedy dominance. -/
def reflect (B : ℕ) (S : Finset ℕ) : Finset ℕ := S.image (fun i=>B-i)
def tailSites (S : Finset ℕ) (t : ℕ) : Finset ℕ := S.filter (fun n=>t≤n)

theorem reflect_injective_on (B : ℕ) (S : Finset ℕ) (hS : ∀ n∈S,n≤B) :
    Set.InjOn (fun i=>B-i) ↑S := by
  intro i hi j hj he
  have hi' := hS i hi
  have hj' := hS j hj
  change B-i=B-j at he
  omega

theorem reflect_card (B : ℕ) (S : Finset ℕ) (hS : ∀ n∈S,n≤B) :
    (reflect B S).card=S.card := Finset.card_image_of_injOn (reflect_injective_on B S hS)

theorem reflect_involution (B : ℕ) (S : Finset ℕ) (hS : ∀ n∈S,n≤B) :
    reflect B (reflect B S)=S := by
  unfold reflect
  rw [Finset.image_image]
  ext n
  constructor
  · intro hn
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hn
    simpa [Function.comp_def,show B-(B-i)=i by have := hS i hi;omega] using hi
  · intro hn
    exact Finset.mem_image.mpr ⟨n,hn,by dsimp [Function.comp_def];have := hS n hn;omega⟩

theorem reflect_independent (B : ℕ) (S : Finset ℕ) (hS : ∀ n∈S,n≤B)
    (hi : ∀ n∈S,n+1∉S) :
    ∀ n∈reflect B S,n+1∉reflect B S := by
  intro n hn hnn
  obtain ⟨i,hiS,hie⟩ := Finset.mem_image.mp hn
  obtain ⟨j,hjS,hje⟩ := Finset.mem_image.mp hnn
  have hiB := hS i hiS
  have hjB := hS j hjS
  have hh : j+1=i := by omega
  exact hi j hjS (hh.symm ▸ hiS)

theorem reflect_prefix_tail (B : ℕ) (S : Finset ℕ) (hS : ∀ n∈S,n≤B) (t : ℕ) (ht : t≤B) :
    preSites (reflect B S) (B-t)=reflect B (tailSites S t) := by
  ext n
  constructor
  · intro hn
    obtain ⟨hnS,hnle⟩ := Finset.mem_filter.mp hn
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hnS
    have hiB := hS i hi
    exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,by omega⟩,rfl⟩
  · intro hn
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨hiS,hit⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨i,hiS,rfl⟩,by omega⟩
#print axioms reflect_prefix_tail

theorem greedy_site_tail (U : Finset ℕ) (B h : ℕ) (hU : ∀ n∈U,n≤B)
    (hfeas : ∃ S⊆U,S.card=h ∧ ∀ n∈S,n+1∉S) :
    ∃ G⊆U,G.card=h ∧ (∀ n∈G,n+1∉G) ∧
      ∀ S⊆U,(∀ n∈S,n+1∉S) → ∀ t,min h (tailSites S t).card≤(tailSites G t).card := by
  obtain ⟨S,hS,hc,hi⟩ := hfeas
  have hS' : ∀ n∈S,n≤B := fun n hn=>hU n (hS hn)
  have hf : ∃ T⊆reflect B U,T.card=h ∧ ∀ n∈T,n+1∉T :=
    ⟨reflect B S,Finset.image_subset_image hS,by rw [reflect_card B S hS',hc],reflect_independent B S hS' hi⟩
  obtain ⟨T,hT,hTc,hTi,hdom⟩ := greedy_site_prefix (reflect B U) h hf
  have hTB : ∀ n∈T,n≤B := by
    intro n hn
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp (hT hn)
    omega
  let G := reflect B T
  have hG : G⊆U := by
    have hh := Finset.image_subset_image hT (f:=fun i=>B-i)
    change G⊆reflect B (reflect B U) at hh
    rwa [reflect_involution B U hU] at hh
  refine ⟨G,hG,by rw [reflect_card B T hTB,hTc],reflect_independent B T hTB hTi,?_⟩
  intro X hX hXi t
  have hXB : ∀ n∈X,n≤B := fun n hn=>hU n (hX hn)
  have hGB : ∀ n∈G,n≤B := fun n hn=>hU n (hG hn)
  by_cases ht:t≤B
  · have h := hdom (reflect B X) (Finset.image_subset_image hX) (reflect_independent B X hXB hXi) (B-t)
    rw [reflect_prefix_tail B X hXB t ht,reflect_card B (tailSites X t) (fun n hn=>hXB n (Finset.mem_filter.mp hn).1)] at h
    have hGT : reflect B G=T := reflect_involution B T hTB
    have hg := reflect_prefix_tail B G hGB t ht
    -- direct equality of the cardinals of the reflected preSites
    have he : (preSites T (B-t)).card=(tailSites G t).card := by
      rw [←hGT,reflect_prefix_tail B G hGB t ht,reflect_card B (tailSites G t) (fun n hn=>hGB n (Finset.mem_filter.mp hn).1)]
    rwa [he] at h
  · have he : tailSites X t=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro n hn
      have hh := Finset.mem_filter.mp hn
      have := hXB n hh.1
      omega
    simp [he]
#print axioms greedy_site_tail
end GreedyPrefixPack
