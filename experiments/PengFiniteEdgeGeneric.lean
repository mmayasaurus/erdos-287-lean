import PengFiniteCRTGeneric
namespace Erdos287
/-- The complete edge-system translation problem is equivalent to
pairwise gcd compatibility, with an LCM-sized witness. -/
theorem peng_finite_edge_translation_generic {ι:Type*} [DecidableEq ι] (E:Finset ι) (a d:ι→ℕ)
    (hD:∀ i∈E,0<d i):
    (∃ u:ℕ,0<u∧u≤E.lcm d∧∀ i∈E,d i∣u+a i) ↔
      ∀ i∈E,∀ j∈E,a i≡a j [MOD Nat.gcd (d i) (d j)] := by
  constructor
  · rintro ⟨u,hu,hL,h⟩ i hi j hj
    exact (peng_two_edge_translation (a i) (a j) (d i) (d j) (hD i hi) (hD j hj)).mp
      ⟨u,hu,h i hi,h j hj⟩
  · intro h
    obtain ⟨x,hx⟩:=peng_finite_crt_generic E a d hD h
    let L:=E.lcm d
    have hL:0<L:=Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr (fun i hi=>(hD i hi).ne'))
    let u:=L-x%L
    have hu:0<u:=by dsimp [u];have hlt:=Nat.mod_lt x hL;omega
    have hul:u≤L:=Nat.sub_le _ _
    refine ⟨u,hu,hul,?_⟩
    intro i hi
    have hxm:x%L≡x [MOD d i]:=by
      have h':x%L≡x [MOD L]:=by unfold Nat.ModEq;simp
      exact h'.of_dvd (Finset.dvd_lcm hi)
    have he:u+x%L=L:=by dsimp [u];omega
    have h1:u+a i≡u+x%L [MOD d i]:=((hx i hi).symm.trans hxm.symm).add_left u
    rw [he] at h1
    exact Nat.modEq_zero_iff_dvd.mp (h1.trans (Nat.modEq_zero_iff_dvd.mpr (Finset.dvd_lcm hi)))
#print axioms peng_finite_edge_translation_generic
end Erdos287
