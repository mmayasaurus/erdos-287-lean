import PengWidth271Stage0
import PengWidthValuationSaturation
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem peng271_extend (B:Finset ℕ) (s:List ℕ) (n c:ℕ) (states:List (List ℕ))
    (hs:s∈states) (hn:n∈peng271Pool c) (hnB:n∈B)
    (hsB:∀ x∈s,x∈B)
    (hspan:∀ x∈B,∀ y∈B,x≤y+271) (hok:width64PairOK B):
    n::s∈peng271Step states c := by
  unfold peng271Step
  apply List.mem_flatMap.mpr
  refine ⟨s,hs,List.mem_append.mpr (Or.inr (List.mem_filter.mpr ⟨List.mem_map.mpr ⟨n,hn,rfl⟩,?_⟩))⟩
  have hsub:∀ x∈n::s,x∈B:=by
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact hnB
    · exact hsB x hx
  unfold peng271Good
  apply Bool.and_eq_true_iff.mpr
  constructor
  · apply List.all_eq_true.mpr
    intro a ha
    apply List.all_eq_true.mpr
    intro b hb
    exact decide_eq_true (hspan a (hsub a ha) b (hsub b hb))
  · apply List.all_eq_true.mpr
    intro i hi
    apply List.all_eq_true.mpr
    intro j hj
    have edge (e:ℕ×ℕ) (he:e∈peng271Pairs (n::s)):
        e∈(B×ˢB).filter (fun e=>e.1<e.2):=by
      obtain ⟨hm,he'⟩:=List.mem_filter.mp he
      obtain ⟨a,ha,hm'⟩:=List.mem_flatMap.mp hm
      obtain ⟨b,hb,heq⟩:=List.mem_map.mp hm'
      subst e
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hsub a ha,hsub b hb⟩,of_decide_eq_true he'⟩
    exact decide_eq_true (hok i (edge i hi) j (edge j hj))
#print axioms peng271_extend


theorem peng271_skip (s:List ℕ) (c:ℕ) (states:List (List ℕ))
    (hs:s∈states) (hsize:9≤s.length+c):s∈peng271Step states c:=by
  unfold peng271Step
  apply List.mem_flatMap.mpr
  exact ⟨s,hs,List.mem_append.mpr (Or.inl (by simp [hsize]))⟩

/-- At every stage, the number of unprocessed low colors is
an upper bound for how many unused labels can still appear. -/
theorem peng271_finish (B:Finset ℕ) (F:Finset ℕ) (v:ℕ→ℕ)
    (hF:F⊆B) (hinj:Set.InjOn v F) (hvc:∀ x∈F,v x<7)
    (hpool:∀ x∈F,x∈peng271Pool (v x))
    (hspan:∀ x∈B,∀ y∈B,x≤y+271) (hok:width64PairOK B)
    (s:List ℕ) (hs:s∈peng271Stage7) (hsB:∀ x∈s,x∈B)
    (hsize:9≤s.length+F.card):False:=by
  let T:ℕ→List (List ℕ):=fun c=>match c with
    |0=>peng271Stage0
    |1=>peng271Stage1
    |2=>peng271Stage2
    |3=>peng271Stage3
    |4=>peng271Stage4
    |5=>peng271Stage5
    |6=>peng271Stage6
    |_=>peng271Stage7
  have ht (c:ℕ) (hc:c<7):peng271Step (T (c+1)) c=T c:=by
    interval_cases c
    · exact peng271_step0
    · exact peng271_step1
    · exact peng271_step2
    · exact peng271_step3
    · exact peng271_step4
    · exact peng271_step5
    · exact peng271_step6
  let G:=fun c=>F.filter (fun x=>v x<c)
  have hg (c:ℕ): (G c).card≤c:=by
    have hsub:(G c).image v⊆Finset.range c:=by
      intro n hn
      obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hn
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hx).2
    have h:=Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn (hinj.mono (Finset.filter_subset _ _)),Finset.card_range] at h
    exact h
  have walk (c:ℕ) (hc:c≤7) (s:List ℕ) (hs:s∈T c)
      (hsB:∀ x∈s,x∈B) (hsize:9≤s.length+(G c).card):False:=by
    induction c generalizing s with
    |zero =>
      have hh:=hg 0
      have hz:(T 0).all (fun s=>s.length<9)=true:=peng271_no_nine_stage0
      have hlt:=of_decide_eq_true (List.all_eq_true.mp hz s hs)
      omega
    |succ c ih =>
      have hc':c<7:=by omega
      by_cases hex:∃ x∈F,v x=c
      · obtain ⟨x,hx,hvx⟩:=hex
        have hnot:x∉G c:=by simp [G,hvx]
        have he:G (c+1)=insert x (G c):=by
          ext y
          simp only [G,Finset.mem_filter,Finset.mem_insert]
          constructor
          · rintro ⟨hy,hvy⟩
            by_cases hlt:v y<c
            · exact Or.inr ⟨hy,hlt⟩
            · exact Or.inl (hinj hy hx (by omega))
          · rintro (rfl|⟨hy,hvy⟩)
            · exact ⟨hx,by omega⟩
            · exact ⟨hy,by omega⟩
        rw [he,Finset.card_insert_of_notMem hnot] at hsize
        have hm:=peng271_extend B s x c (T (c+1)) hs (by simpa [hvx] using hpool x hx) (hF hx) hsB hspan hok
        rw [ht c hc'] at hm
        exact ih (by omega) (x::s) hm (by
          intro y hy
          rcases List.mem_cons.mp hy with rfl|hy
          · exact hF hx
          · exact hsB _ hy) (by simp;omega)
      · have he:G (c+1)=G c:=by
          ext x
          simp only [G,Finset.mem_filter]
          constructor
          · rintro ⟨hx,hv⟩
            exact ⟨hx,by
              by_contra hn
              exact hex ⟨x,hx,by omega⟩⟩
          · rintro ⟨hx,hv⟩
            exact ⟨hx,by omega⟩
        rw [he] at hsize
        have hgc:=hg c
        have hm:=peng271_skip s c (T (c+1)) hs (by omega)
        rw [ht c hc'] at hm
        exact ih (by omega) s hm hsB hsize
  have he:G 7=F:=Finset.filter_true_of_mem hvc
  exact walk 7 (by decide) s hs hsB (by rwa [he])
#print axioms peng271_finish
end Erdos287
