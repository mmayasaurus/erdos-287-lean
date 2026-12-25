import Mathlib.Tactic
import ArithmeticCorePeel
open scoped BigOperators
namespace ArithmeticCoreTransfer
open ArithmeticCorePeel
/-- Encode a row as a finite bit mask, assuming matching residues. -/
theorem force_mask (q : ℕ) (w : List ℕ) (a b : Fin (2^w.length))
    (hi : injectiveMenu q w) (h : residue q w a.val=residue q w b.val) : a=b := hi a b h

/-- For each row use the exact masks from two putative assignments.
All ten initial and two reduced rows must have identical masks.
The local residual menu has at most three assignments. -/
theorem all_peeled_masks_forced
    (a47 b47 : Fin 16) (a67 b67 a71 b71 a79 b79 : Fin 8)
    (a83 b83 a89 b89 : Fin 16) (a97 b97 : Fin 8) (a103 b103 : Fin 16)
    (a107 b107 : Fin 8) (a109 b109 a59 b59 : Fin 16) (a73 b73 : Fin 8)
    (h47 : residue 47 [20,6,17,25] a47.val=residue 47 [20,6,17,25] b47.val)
    (h67 : residue 67 [19,6,28] a67.val=residue 67 [19,6,28] b67.val)
    (h71 : residue 71 [18,10,58] a71.val=residue 71 [18,10,58] b71.val)
    (h79 : residue 79 [45,43,33] a79.val=residue 79 [45,43,33] b79.val)
    (h83 : residue 83 [21,71,52,15] a83.val=residue 83 [21,71,52,15] b83.val)
    (h89 : residue 89 [67,71,78,79] a89.val=residue 89 [67,71,78,79] b89.val)
    (h97 : residue 97 [58,85,43] a97.val=residue 97 [58,85,43] b97.val)
    (h103 : residue 103 [34,26,44,13] a103.val=residue 103 [34,26,44,13] b103.val)
    (h107 : residue 107 [71,27,61] a107.val=residue 107 [71,27,61] b107.val)
    (h109 : residue 109 [82,87,41,12] a109.val=residue 109 [82,87,41,12] b109.val)
    (h59 : residue 59 [37,16,55,48] a59.val=residue 59 [37,16,55,48] b59.val)
    (h73 : residue 73 [29,64,8] a73.val=residue 73 [29,64,8] b73.val) :
    a47=b47 ∧ a67=b67 ∧ a71=b71 ∧ a79=b79 ∧ a83=b83 ∧ a89=b89 ∧
    a97=b97 ∧ a103=b103 ∧ a107=b107 ∧ a109=b109 ∧ a59=b59 ∧ a73=b73 := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩ := ten_initial_injections
  obtain ⟨h11,h12⟩ := second_phase
  exact ⟨h1 a47 b47 h47,h2 a67 b67 h67,h3 a71 b71 h71,h4 a79 b79 h79,
    h5 a83 b83 h83,h6 a89 b89 h89,h7 a97 b97 h97,h8 a103 b103 h103,
    h9 a107 b107 h107,h10 a109 b109 h109,h11 a59 b59 h59,h12 a73 b73 h73⟩

#print axioms all_peeled_masks_forced
end ArithmeticCoreTransfer
