import PengWidth119Stages
import PengWidthValuationSaturation
namespace Erdos287
set_option maxHeartbeats 0
theorem peng119_extend (B:Finset ℕ) (s:List ℕ) (n c:ℕ) (states:List (List ℕ))
    (hs:s∈states) (hn:n∈peng119Pool c) (hnB:n∈B)
    (hsB:∀ x∈s,x∈B)
    (hspan:∀ x∈B,∀ y∈B,x≤y+119) (hok:width64PairOK B):
    n::s∈peng119Step states c := by
  unfold peng119Step
  apply List.mem_flatMap.mpr
  refine ⟨s,hs,List.mem_filter.mpr ⟨List.mem_map.mpr ⟨n,hn,rfl⟩,?_⟩⟩
  have hsub:∀ x∈n::s,x∈B:=by
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact hnB
    · exact hsB x hx
  unfold peng119Good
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
    have edge (e:ℕ×ℕ) (he:e∈peng119Pairs (n::s)):
        e∈(B×ˢB).filter (fun e=>e.1<e.2):=by
      obtain ⟨hm,he'⟩:=List.mem_filter.mp he
      obtain ⟨a,ha,hm'⟩:=List.mem_flatMap.mp hm
      obtain ⟨b,hb,heq⟩:=List.mem_map.mp hm'
      subst e
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hsub a ha,hsub b hb⟩,of_decide_eq_true he'⟩
    exact decide_eq_true (hok i (edge i hi) j (edge j hj))
#print axioms peng119_extend

theorem peng119_no_normalized (B:Finset ℕ)
    (h55:55∈B) (h119:119∈B)
    (hpool:∀ c<6,∃ a∈B,a∈peng119Pool c)
    (hspan:∀ x∈B,∀ y∈B,x≤y+119) (hok:width64PairOK B):False:=by
  obtain ⟨a5,h5,hp5⟩:=hpool 5 (by decide)
  obtain ⟨a4,h4,hp4⟩:=hpool 4 (by decide)
  obtain ⟨a3,h3,hp3⟩:=hpool 3 (by decide)
  obtain ⟨a2,h2,hp2⟩:=hpool 2 (by decide)
  obtain ⟨a1,h1,hp1⟩:=hpool 1 (by decide)
  obtain ⟨a0,h0,hp0⟩:=hpool 0 (by decide)
  have h6:[55,119]∈peng119Stage6:=by simp [peng119Stage6]
  have hs6:∀ x∈[55,119],x∈B:=by simp [h55,h119]
  have m5:=peng119_extend B [55,119] a5 5 _ h6 hp5 h5 hs6 hspan hok
  rw [peng119_step5] at m5
  have hs5:∀ x∈[a5,55,119],x∈B:=by simp [h5,h55,h119]
  have m4:=peng119_extend B [a5,55,119] a4 4 _ m5 hp4 h4 hs5 hspan hok
  rw [peng119_step4] at m4
  have hs4:∀ x∈[a4,a5,55,119],x∈B:=by simp [h4,h5,h55,h119]
  have m3:=peng119_extend B [a4,a5,55,119] a3 3 _ m4 hp3 h3 hs4 hspan hok
  rw [peng119_step3] at m3
  have hs3:∀ x∈[a3,a4,a5,55,119],x∈B:=by simp [h3,h4,h5,h55,h119]
  have m2:=peng119_extend B [a3,a4,a5,55,119] a2 2 _ m3 hp2 h2 hs3 hspan hok
  rw [peng119_step2] at m2
  have hs2:∀ x∈[a2,a3,a4,a5,55,119],x∈B:=by simp [h2,h3,h4,h5,h55,h119]
  have m1:=peng119_extend B [a2,a3,a4,a5,55,119] a1 1 _ m2 hp1 h1 hs2 hspan hok
  rw [peng119_step1] at m1
  have hs1:∀ x∈[a1,a2,a3,a4,a5,55,119],x∈B:=by simp [h1,h2,h3,h4,h5,h55,h119]
  have m0:=peng119_extend B [a1,a2,a3,a4,a5,55,119] a0 0 _ m1 hp0 h0 hs1 hspan hok
  rw [peng119_step0] at m0
  simp [peng119Stage0] at m0
#print axioms peng119_no_normalized
end Erdos287
