import RankBudgetAffine
open scoped BigOperators
namespace Erdos287
/-- Exact arithmetic of the one-sided rank-conditioned [11,68]
fixture. The ordinary modulus allows the target; the strengthened
rank modulus does not. The rank menu verification is separate. -/
def rank1168D:ℕ:=79211881234889091923261227200
def rank1168Target:ℤ:=56399212906840543083625550337
def rank1168Ref:ℤ:=56841459201926857387192382250
def rank1168Menus:List (List ℕ):=
 [[12],[14],[16],[18],[20],[22],[24],[26,27],[28,29],[30,31],[32,33],[34,35],[39],[45],
  [49,50,51],[51,55],[55,56,57],[57,63],[63,64,65]]
def rank1168G:ℤ:=901181461800839

theorem rank1168_strict_arithmetic:
    (39181802686993:ℤ)∣rank1168Target-rank1168Ref ∧
    ¬rank1168G∣rank1168Target-rank1168Ref ∧
    rank1168G=23*39181802686993 := by decide +kernel

theorem rank1168_menu_divisibility:
    ∀ L∈rank1168Menus,∀ x∈L,∀ y∈L, rank1168G∣
      ((rank1168D/x:ℕ):ℤ)-((rank1168D/y:ℕ):ℤ) := by
  decide +kernel

theorem rank1168_relaxed_envelope:
    ((rank1168Menus.map (fun L=>((rank1168D/L.getLastD 1:ℕ):ℤ))).sum)≤rank1168Target ∧
    rank1168Target≤((rank1168Menus.map (fun L=>((rank1168D/L.headD 1:ℕ):ℤ))).sum) := by decide +kernel

#print axioms rank1168_strict_arithmetic
#print axioms rank1168_menu_divisibility
#print axioms rank1168_relaxed_envelope
end Erdos287
