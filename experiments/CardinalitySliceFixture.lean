import CardinalitySliceRow
import ForcedRowTargetTransfer
open scoped BigOperators
namespace Erdos287

def threshold13L (k:ℕ):ℕ:= if k=0 then 0 else if k=1 then 3 else if k=2 then 4 else 6
def threshold13H (k:ℕ):ℕ:= if k=0 then 6 else if k=1 then 6 else if k=2 then 4 else 3

/-- Only four cardinality intervals have to be checked; the coarse
interval [12,25] does contain a multiple of 13. -/
theorem card_slice_13_52_cert :
    ∀ k≤({2,3,4}:Finset ℕ).card,
      ((∑ c∈({1}:Finset ℕ),12/c)+(k*threshold13L k-∑ c∈({2,3,4}:Finset ℕ),(threshold13L k-12/c))+13-1)/13>
      ((∑ c∈({1}:Finset ℕ),12/c)+k*threshold13H k+∑ c∈({2,3,4}:Finset ℕ),(12/c-threshold13H k))/13 := by
  intro k hk
  have h:k≤3:=by simpa using hk
  interval_cases k <;> decide +kernel

theorem card_slice_13_52 (A:Finset ℕ)
    (hA:A⊆Finset.Icc 13 52) (h13:13∈A)
    (hpass:(∑ n∈A,Nat.lcmUpto 52/n)%13=0) : False := by
  letI:Fact (Nat.Prime 13):=⟨by decide +kernel⟩
  have hA':∀ n∈A,13≤n ∧ n≤52:=fun n hn=>Finset.mem_Icc.mp (hA hn)
  have hpool:ordinaryRowCofactors A 13⊆Finset.Icc 1 4:=
    common_endpoint_cofactors A 13 52 13 13 13 (by decide) (by decide) (by decide) (by decide) hA'
  have hnum:=actual_forced_row_numerator A (Finset.Icc 1 4) 52 13 12
    (by decide) (by decide) (fun n hn=>⟨by have :=(hA' n hn).1;omega,(hA' n hn).2⟩)
    hpool (by decide +kernel) hpass
  have hF:({1}:Finset ℕ)⊆ordinaryRowCofactors A 13:=by
    intro c hc
    have hc':c=1:=Finset.mem_singleton.mp hc
    subst c
    exact (ordinary_row_image_mem A 13 1 (by decide)).mpr h13
  have hS:ordinaryRowCofactors A 13⊆({1}:Finset ℕ)∪{2,3,4}:=by
    apply hpool.trans
    decide +kernel
  exact cardinality_slice_thresholds 13 12 {1} {2,3,4} _ threshold13L threshold13H
    (by decide) hF hS card_slice_13_52_cert hnum

def threshold39L (k:ℕ):ℕ:= if k=0 then 0 else if k=1 then 10 else if k=2 then 12 else 15
def threshold39H (k:ℕ):ℕ:= if k=0 then 15 else if k=1 then 15 else if k=2 then 12 else 10

theorem card_slice_39_78_cert :
    ∀ k≤({4,5,6}:Finset ℕ).card,
      ((∑ c∈({3}:Finset ℕ),60/c)+(k*threshold39L k-∑ c∈({4,5,6}:Finset ℕ),(threshold39L k-60/c))+13-1)/13>
      ((∑ c∈({3}:Finset ℕ),60/c)+k*threshold39H k+∑ c∈({4,5,6}:Finset ℕ),(60/c-threshold39H k))/13 := by
  intro k hk
  have h:k≤3:=by simpa using hk
  interval_cases k <;> decide +kernel

theorem card_slice_39_78 (A:Finset ℕ)
    (hA:A⊆Finset.Icc 39 78) (h39:39∈A)
    (hpass:(∑ n∈A,Nat.lcmUpto 78/n)%13=0) : False := by
  letI:Fact (Nat.Prime 13):=⟨by decide +kernel⟩
  have hA':∀ n∈A,39≤n ∧ n≤78:=fun n hn=>Finset.mem_Icc.mp (hA hn)
  have hpool:ordinaryRowCofactors A 13⊆Finset.Icc 3 6:=
    common_endpoint_cofactors A 39 78 13 13 13 (by decide) (by decide) (by decide) (by decide) hA'
  have hnum:=actual_forced_row_numerator A (Finset.Icc 3 6) 78 13 60
    (by decide) (by decide) (fun n hn=>⟨by have :=(hA' n hn).1;omega,(hA' n hn).2⟩)
    hpool (by decide +kernel) hpass
  have hF:({3}:Finset ℕ)⊆ordinaryRowCofactors A 13:=by
    intro c hc
    have hc':c=3:=Finset.mem_singleton.mp hc
    subst c
    exact (ordinary_row_image_mem A 13 3 (by decide)).mpr h39
  have hS:ordinaryRowCofactors A 13⊆({3}:Finset ℕ)∪{4,5,6}:=by
    apply hpool.trans
    decide +kernel
  exact cardinality_slice_thresholds 13 60 {3} {4,5,6} _ threshold39L threshold39H
    (by decide) hF hS card_slice_39_78_cert hnum
#print axioms card_slice_13_52_cert
#print axioms card_slice_13_52
#print axioms card_slice_39_78_cert
#print axioms card_slice_39_78
end Erdos287
