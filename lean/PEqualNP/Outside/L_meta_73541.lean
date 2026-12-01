import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73541_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.NestedCover

def gates : List Gate :=
  [⟨.or, [3, 9]⟩,
   ⟨.or, [1, 8]⟩,
   ⟨.or, [4, 10]⟩,
   ⟨.or, [2, 11]⟩,
   ⟨.and, [12, 13]⟩,
   ⟨.or, [7, 14]⟩,
   ⟨.or, [0, 15]⟩,
   ⟨.or, [10, 11]⟩,
   ⟨.and, [16, 17]⟩,
   ⟨.not, [18]⟩]

def circ : Circuit := ⟨gates, 19⟩

lemma gates_ok :
    ∀ g ∈ gates, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧
      g.inputs.length ≤ 2 := by
  letI : DecidableEq GateOp := gateOpDecEq
  decide

lemma reads_back : ReadsBack 10 circ := by decide

lemma size_ok : circ.size ≤ 10 := by decide

end PEqualNP.Outside.L_meta_73541_aux

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
theorem PEqualNP.Outside.L_meta_73541 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24755559 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_73541_aux.circ,
    PEqualNP.Outside.L_meta_73541_aux.gates_ok,
    PEqualNP.Outside.L_meta_73541_aux.reads_back,
    PEqualNP.Outside.L_meta_73541_aux.size_ok, ?_⟩
  decide +kernel
