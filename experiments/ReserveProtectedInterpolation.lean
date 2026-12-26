import ReserveProtectedSites
import BoundedPassingMaskPath
open scoped BigOperators
namespace Erdos287

/-- Strengthen the bounded path theorem to preserve every site
common to the starting masks. This allows reserve neighborhoods
to stay selected during interpolation. -/
theorem protected_passing_path {I G:Type*} [DecidableEq I] [AddCommGroup G]
    (A B E:Finset ℕ) (a b Q M:ℕ) (label:ℕ→I) (U:Finset I)
    (w:ℕ→G) (t:G) (z:ℚ)
    (hA:gapSafe A a b) (hB:gapSafe B a b)
    (hAI:A⊆Finset.Icc a b) (hBI:B⊆Finset.Icc a b)
    (ha:0<a) (hQ:0<Q)
    (hU:∀ n∈(A\B)∪(B\A),label n∈U)
    (hbase:∑ n∈A,w n=t)
    (hz:∀ i∈U,signedDelta A B w (mixedBlockSites A B label {i})=0)
    (hE:Q*E.card≤M)
    (hmix:∀ i,(∃ n∈A\B,label n=i)→(∃ n∈B\A,label n=i)→mixedBlockSites A B label {i}⊆E)
    (hsingle:∀ i∈U,Q*(mixedBlockSites A B label {i}).card≤M)
    (hlo:∑ n∈A,(1:ℚ)/n≤z) (hhi:z≤∑ n∈B,(1:ℚ)/n) :
    ∃ S⊆Finset.Icc a b,A∩B⊆S ∧ gapSafe S a b ∧ (∑ n∈S,w n)=t ∧
      |(∑ n∈S,(1:ℚ)/n)-z|≤(M:ℚ)/(Q*a) := by
  classical
  obtain ⟨⟨L,hpath⟩,hfinal,hpass⟩ :=
    mixed_sink_path_certificate A B a b label U w t hA hB hAI hBI hU hbase hz
  let f := fun C:Finset I=>∑ n∈mixedMask A B (mixedBlockSites A B label C),(1:ℚ)/n
  have hf0 : f ∅=∑ n∈A,(1:ℚ)/n := by simp [f,mixedBlockSites,mixedMask]
  have hfU : f U=∑ n∈B,(1:ℚ)/n := by dsimp [f]; rw [hfinal]
  have hcard := sink_path_step_budget A B E label U ∅ L Q M hE hmix hsingle hpath
  have hstep : ∀ C S:Finset I,C⊆U→S⊆U\C→S∈L→|f (C∪S)-f C|≤(M:ℚ)/(Q*a) := by
    intro C S hc hs hm
    have hd : Disjoint C S := Finset.disjoint_left.mpr (fun i hi hs'=> (Finset.mem_sdiff.mp (hs hs')).2 hi)
    have hh := sink_mass_step A B label C S a ha (fun n hn=>(Finset.mem_Icc.mp (hAI hn)).1)
      (fun n hn=>(Finset.mem_Icc.mp (hBI hn)).1) hd
    have hQ' : (0:ℚ)<Q := by exact_mod_cast hQ
    have ha' : (0:ℚ)<a := by exact_mod_cast ha
    have hc' : (Q:ℚ)*((mixedBlockSites A B label S).card:ℚ)≤M := by exact_mod_cast hcard S hm
    have hbound : ((mixedBlockSites A B label S).card:ℚ)/a≤(M:ℚ)/(Q*a) := by
      apply (div_le_div_iff₀ ha' (by positivity)).2
      nlinarith [mul_le_mul_of_nonneg_right hc' ha'.le]
    exact hh.trans hbound
  obtain ⟨C,hCU,hcl,hclose⟩ := bounded_path_crossing U (blockEdge A B label) f
    ((M:ℚ)/(Q*a)) z (by positivity) ∅ L hpath (by rw [hf0]; exact hlo)
    (by rw [hfU]; exact hhi) hstep (by simp [EdgeClosed]) (Finset.empty_subset _)
  let V := mixedMask A B (mixedBlockSites A B label C)
  have hV : V⊆Finset.Icc a b :=
    (mixed_mask_subset_union A B _).trans (Finset.union_subset hAI hBI)
  have hkeep:A∩B⊆V := by
    intro n hn
    obtain ⟨h1,h2⟩ := Finset.mem_inter.mp hn
    exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨h1,fun h=>(Finset.mem_sdiff.mp (Finset.mem_inter.mp h).1).2 h2⟩)
  exact ⟨V,hV,hkeep,(hpass C hCU hcl).1,(hpass C hCU hcl).2,hclose⟩
#print axioms protected_passing_path
end Erdos287
