import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73211_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.NestedCover

def gates : List Gate :=
  [⟨.and, [4, 8]⟩,
   ⟨.and, [3, 7]⟩,
   ⟨.or, [6, 11]⟩,
   ⟨.or, [5, 12]⟩,
   ⟨.or, [0, 10]⟩,
   ⟨.not, [14]⟩,
   ⟨.or, [4, 8]⟩,
   ⟨.and, [15, 16]⟩,
   ⟨.or, [13, 17]⟩]

def circ : Circuit := ⟨gates, 18⟩

lemma gates_ok :
    ∀ g ∈ gates, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧
      g.inputs.length ≤ 2 := by
  letI : DecidableEq GateOp := gateOpDecEq
  decide

lemma reads_back : ReadsBack 10 circ := by decide

lemma size_ok : circ.size ≤ 9 := by decide

end PEqualNP.Outside.L_meta_73211_aux

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
theorem PEqualNP.Outside.L_meta_73211 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24620387 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_73211_aux.circ,
    PEqualNP.Outside.L_meta_73211_aux.gates_ok,
    PEqualNP.Outside.L_meta_73211_aux.reads_back,
    PEqualNP.Outside.L_meta_73211_aux.size_ok, ?_⟩
  decide +kernel
