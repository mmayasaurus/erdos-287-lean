import ThreeBandSmoothSupply
open scoped BigOperators
namespace Erdos287
noncomputable section
/-- The product family formed by selecting one element from each band. -/
def bandProductFamily : List (Finset ℕ) → Finset (Finset ℕ)
  | []=>{∅}
  | Q::Qs=>(bandProductFamily Qs).biUnion (fun A=>Q.image (fun q=>insert q A))

theorem bandProductFamily_subset (Qs:List (Finset ℕ)) (A:Finset ℕ)
    (hA:A∈bandProductFamily Qs) : ∀ q∈A,∃ Q∈Qs,q∈Q := by
  classical
  induction Qs generalizing A with
  | nil=>
    simp [bandProductFamily] at hA
    subst A
    simp
  | cons Q Qs ih=>
    obtain ⟨B,hB,hAB⟩:=Finset.mem_biUnion.mp hA
    obtain ⟨r,hr,rfl⟩:=Finset.mem_image.mp hAB
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl|hq
    · exact ⟨Q,by simp,hr⟩
    · obtain ⟨R,hR,hqr⟩:=ih B hB q hq
      exact ⟨R,by simp [hR],hqr⟩

theorem bandProductFamily_mass (Qs:List (Finset ℕ))
    (hd:Qs.Pairwise (fun Q R=>Disjoint Q R)) :
    reciprocalProductMass (bandProductFamily Qs)=
      (Qs.map (fun Q:Finset ℕ=>∑ q∈Q,(1:ℝ)/(q:ℝ))).prod := by
  classical
  induction Qs with
  | nil=>simp [bandProductFamily,reciprocalProductMass]
  | cons Q Qs ih=>
    rw [bandProductFamily,reciprocalProductMass_extend,ih (List.pairwise_cons.mp hd).2,List.map_cons,List.prod_cons,mul_comm]
    intro A hA
    apply Finset.disjoint_left.mpr
    intro q hq hqQ
    obtain ⟨R,hR,hqR⟩:=bandProductFamily_subset Qs A hA q hq
    exact Finset.disjoint_left.mp ((List.pairwise_cons.mp hd).1 R hR) hqQ hqR

/-- The product family automatically inherits multiplicative
bounds from its bands, independent of their number. -/
theorem bandProductFamily_geometry (Qs:List (Finset ℕ)) (lo hi:Finset ℕ→ℕ)
    (hd:Qs.Pairwise (fun Q R=>Disjoint Q R))
    (hb:∀ Q∈Qs,∀ q∈Q,lo Q≤q∧q≤hi Q)
    (A:Finset ℕ) (hA:A∈bandProductFamily Qs) :
    (Qs.map lo).prod≤∏ q∈A,q ∧ (∏ q∈A,q)≤(Qs.map hi).prod := by
  classical
  induction Qs generalizing A with
  | nil=>
    simp [bandProductFamily] at hA
    subst A
    simp
  | cons Q Qs ih=>
    obtain ⟨B,hB,hAB⟩:=Finset.mem_biUnion.mp hA
    obtain ⟨r,hr,rfl⟩:=Finset.mem_image.mp hAB
    have hnot:r∉B:=by
      intro h
      obtain ⟨R,hR,hrR⟩:=bandProductFamily_subset Qs B hB r h
      exact Finset.disjoint_left.mp ((List.pairwise_cons.mp hd).1 R hR) hr hrR
    have hh:=ih (List.pairwise_cons.mp hd).2 (fun R hR=>hb R (by simp [hR])) B hB
    have hrb:=hb Q (by simp) r hr
    rw [Finset.prod_insert hnot,List.map_cons,List.prod_cons,List.map_cons,List.prod_cons]
    exact ⟨Nat.mul_le_mul hrb.1 hh.1,Nat.mul_le_mul hrb.2 hh.2⟩

#print axioms bandProductFamily_subset
#print axioms bandProductFamily_mass
#print axioms bandProductFamily_geometry
end
end Erdos287

namespace Erdos287
open Filter
/-- A finite list of distinct, separated power bands has uniformly
positive reciprocal product mass even after excluding any one prime. -/
theorem eventually_many_band_mass (B:List (ℕ×ℕ))
    (hb:∀ b∈B,1≤b.1∧b.1<b.2)
    (hd:B.Pairwise (fun a b=>a.2<b.1)) :
    ∀ᶠ n:ℕ in atTop,∀ p:ℕ,
      (B.map (fun b=>((b.2-b.1:ℕ):ℝ)/(10*(b.2:ℝ)*Real.log 2))).prod≤
        reciprocalProductMass (bandProductFamily
          (B.map (fun b=>(dyadicPrimeBand b.1 b.2 n).erase p))) := by
  induction B with
  | nil=>simp [bandProductFamily,reciprocalProductMass]
  | cons b B ih=>
    have hb1:=hb b (by simp)
    have hb2:∀ z∈B,1≤z.1∧z.1<z.2:=fun z hz=>hb z (by simp [hz])
    have hdt: B.Pairwise (fun a b=>a.2<b.1):=(List.pairwise_cons.mp hd).2
    filter_upwards [ih hb2 hdt,eventual_erased_band_mass b.1 b.2 hb1.1 hb1.2,
      eventually_ge_atTop (1:ℕ)] with n h1 h2 hn
    intro p
    rw [List.map_cons,List.prod_cons,List.map_cons,bandProductFamily,reciprocalProductMass_extend]
    · have hlog:0<Real.log 2:=Real.log_pos (by norm_num)
      have hpos:(0:ℝ)≤((b.2-b.1:ℕ):ℝ)/(10*(b.2:ℝ)*Real.log 2):=by positivity
      have hpProd:0≤(B.map (fun b=>((b.2-b.1:ℕ):ℝ)/(10*(b.2:ℝ)*Real.log 2))).prod:=by
        apply List.prod_nonneg
        intro x hx
        obtain ⟨z,hz,rfl⟩:=List.mem_map.mp hx
        positivity
      rw [mul_comm]
      exact mul_le_mul (h1 p) (h2 p) (by positivity) (hpProd.trans (h1 p))
    · intro A hA
      apply Finset.disjoint_left.mpr
      intro q hq hqb
      obtain ⟨Q,hQ,hqQ⟩:=bandProductFamily_subset _ A hA q hq
      obtain ⟨z,hz,rfl⟩:=List.mem_map.mp hQ
      have hz1:=hb2 z hz
      have hh:b.2<z.1:=(List.pairwise_cons.mp hd).1 z hz
      have hbn:1≤b.1*n:=by nlinarith
      have hzn:1≤z.1*n:=by nlinarith
      have hsep:b.2*n<z.1*n:=Nat.mul_lt_mul_of_pos_right hh (by omega)
      exact Finset.disjoint_left.mp (dyadicPrimeBand_disjoint b.1 b.2 z.1 z.2 n hbn hzn hsep)
        (Finset.mem_of_mem_erase hqb) (Finset.mem_of_mem_erase hqQ)

#print axioms eventually_many_band_mass
end Erdos287

namespace Erdos287
/-- The band family is used without explicit enumeration in the
conditional count theorem; a finite band design is enough. -/
theorem many_band_supply_transfer (Qs:List (Finset ℕ)) (lo hi:Finset ℕ→ℕ)
    (hd:Qs.Pairwise (fun Q R=>Disjoint Q R))
    (hb:∀ Q∈Qs,∀ q∈Q,lo Q≤q∧q≤hi Q)
    (U V Y L k ε p:ℕ) (hU:0<U) (hUV:U≤V) (hL:2≤L)
    (hK:V<L^(k+1)) (hp:p.Prime) (hp2:p≠2) (hε:ε<2)
    (hP:∀ Q∈Qs,∀ q∈Q,q.Prime∧L≤q∧q≤Y∧q≠p∧q≠2)
    (hprod:0<(Qs.map lo).prod)
    (hcof:V≤Y*(Qs.map lo).prod)
    (hW:8*(Qs.map hi).prod≤V-U) :
    (((V-U:ℕ):ℝ)/8)*(Qs.map (fun Q:Finset ℕ=>∑ q∈Q,(1:ℝ)/(q:ℝ))).prod≤
      (2:ℝ)^k*((@Finset.filter ℕ (fun s=>s%2=ε∧s.Coprime p∧∀ q:ℕ,q.Prime→q∣s→q≤Y)
        (Classical.decPred _) (Finset.Icc U V)).card:ℝ) := by
  rw [←bandProductFamily_mass Qs hd]
  apply parity_smooth_supply_from_mass U V Y L k ε p hU hUV hL hK hp hp2 hε
  · intro A hA q hq
    obtain ⟨Q,hQ,hqQ⟩:=bandProductFamily_subset Qs A hA q hq
    exact hP Q hQ q hqQ
  · intro A hA
    exact hprod.trans_le (bandProductFamily_geometry Qs lo hi hd hb A hA).1
  · intro A hA
    have hg: (Qs.map lo).prod≤∏ q∈A,q:=(bandProductFamily_geometry Qs lo hi hd hb A hA).1
    have hp':0<∏ q∈A,q:=hprod.trans_le hg
    apply (Nat.div_le_iff_le_mul_add_pred hp').2
    have hh:V≤(∏ q∈A,q)*Y:=by
      exact hcof.trans (by simpa only [mul_comm Y] using Nat.mul_le_mul_left Y hg)
    omega
  · intro A hA
    exact (Nat.mul_le_mul_left 8 (bandProductFamily_geometry Qs lo hi hd hb A hA).2).trans hW
#print axioms many_band_supply_transfer
end Erdos287
