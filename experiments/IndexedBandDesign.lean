import ManyBandProductSupply
open Filter
open scoped BigOperators
namespace Erdos287
/-- Equal-width exponent bands with integer parameters; the gap of
one index between bands guarantees disjointness for n≥1. -/
def exponentBandDesign (D:ℕ) : List (ℕ×ℕ) :=
  (List.range D).map (fun i=>(4*D*D-4*D+2*i,4*D*D-4*D+2*i+1))

theorem exponentBandDesign_valid (D:ℕ) (hD:2≤D) :
    (∀ b∈exponentBandDesign D,1≤b.1∧b.1<b.2) ∧
    (exponentBandDesign D).Pairwise (fun a b=>a.2<b.1) := by
  constructor
  · intro b hb
    obtain ⟨i,hi,rfl⟩:=List.mem_map.mp hb
    have hd:4*D+1≤4*D*D:=by nlinarith
    simp
    omega
  · unfold exponentBandDesign
    rw [List.pairwise_map]
    apply List.Pairwise.imp _ (List.pairwise_lt_range (n:=D))
    intro a b h
    simp
    omega

theorem exponentBandDesign_bounds (D:ℕ) (hD:2≤D) (b:ℕ×ℕ)
    (hb:b∈exponentBandDesign D) :
    4*D*D-4*D≤b.1 ∧ b.2≤4*D*D ∧ b.1+1=b.2:=by
  obtain ⟨i,hi,rfl⟩:=List.mem_map.mp hb
  have hiD:=List.mem_range.mp hi
  have hh:4*D≤4*D*D:=by nlinarith
  simp
  omega

theorem sum_design_lower (D:ℕ) (hD:2≤D) :
    ((exponentBandDesign D).map Prod.fst).sum =
      D*(4*D*D-4*D)+D*(D-1) := by
  unfold exponentBandDesign
  rw [List.map_map]
  change ((List.range D).map (fun i=>4*D*D-4*D+2*i)).sum=_
  have H:∀ (d A:ℕ),((List.range d).map (fun i=>A+2*i)).sum=d*A+d*(d-1):=by
    intro d A
    induction d with
    | zero=>simp
    | succ d ih=>
      rw [List.range_succ,List.map_append,List.sum_append,ih]
      simp
      cases d with
      | zero=>simp
      | succ d=>simp [Nat.succ_sub_one];ring
  exact H D (4*D*D-4*D)

theorem sum_design_upper (D:ℕ) (hD:2≤D) :
    ((exponentBandDesign D).map Prod.snd).sum =
      D*(4*D*D-4*D+1)+D*(D-1) := by
  unfold exponentBandDesign
  rw [List.map_map]
  change ((List.range D).map (fun i=>4*D*D-4*D+2*i+1)).sum=_
  have H:∀ (d A:ℕ),((List.range d).map (fun i=>A+2*i+1)).sum=d*(A+1)+d*(d-1):=by
    intro d A
    induction d with
    | zero=>simp
    | succ d ih=>
      rw [List.range_succ,List.map_append,List.sum_append,ih]
      simp
      cases d with
      | zero=>simp
      | succ d=>simp [Nat.succ_sub_one];ring
  exact H D (4*D*D-4*D)

#print axioms exponentBandDesign_valid
#print axioms exponentBandDesign_bounds
#print axioms sum_design_lower
#print axioms sum_design_upper
end Erdos287

namespace Erdos287
/-- The explicit design straddles the required cofactor threshold
with positive exponent slack on both sides, for any D≥2. -/
theorem exponentBandDesign_slack (D:ℕ) (hD:2≤D) :
    (D-1)*(4*D*D)+1≤((exponentBandDesign D).map Prod.fst).sum ∧
    ((exponentBandDesign D).map Prod.snd).sum+1≤D*(4*D*D) := by
  rw [sum_design_lower D hD,sum_design_upper D hD]
  have hh:4*D≤4*D*D:=by nlinarith
  have he:4*D*D-4*D+4*D=4*D*D:=by omega
  have hd:D-1+1=D:=by omega
  have hs:D*(4*D*D-4*D)+D*(4*D)=D*(4*D*D):=by rw [←Nat.mul_add,he]
  have hs2:D*(D-1)+D=D*D:=by rw [←Nat.mul_succ,show (D-1).succ=D by omega]
  have hs3:(D-1)*(4*D*D)+4*D*D=D*(4*D*D):=by rw [←Nat.succ_mul,show (D-1).succ=D by omega]
  constructor <;> nlinarith

#print axioms exponentBandDesign_slack
end Erdos287

namespace Erdos287
/-- For fixed D the chosen D bands retain a positive mass uniformly
in the removed prime. This supplies a positive constant for every
desired exponent, not a uniform constant in D. -/
theorem eventual_indexed_band_mass (D:ℕ) (hD:2≤D) :
    ∃ ρ:ℝ,0<ρ∧∀ᶠ n:ℕ in atTop,∀ p:ℕ,
      ρ≤reciprocalProductMass (bandProductFamily
        ((exponentBandDesign D).map (fun b=>(dyadicPrimeBand b.1 b.2 n).erase p))) := by
  have hb:=exponentBandDesign_valid D hD
  refine ⟨((exponentBandDesign D).map (fun b=>((b.2-b.1:ℕ):ℝ)/(10*(b.2:ℝ)*Real.log 2))).prod,?_,?_⟩
  · apply List.prod_pos
    intro x hx
    obtain ⟨b,hb',rfl⟩:=List.mem_map.mp hx
    have h:=hb.1 b hb'
    have hlog:0<Real.log 2:=Real.log_pos (by norm_num)
    have hb2:0<(b.2:ℝ):=by exact_mod_cast (show 0<b.2 by omega)
    exact div_pos (by exact_mod_cast (show 0<b.2-b.1 by omega)) (by positivity)
  · exact eventually_many_band_mass _ hb.1 hb.2

#print axioms eventual_indexed_band_mass
end Erdos287
