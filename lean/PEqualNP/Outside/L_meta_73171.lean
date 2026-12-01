import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73171_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.NestedCover

def gates : List Gate :=
  [⟨.and, [0, 8]⟩,
   ⟨.or, [2, 9]⟩,
   ⟨.or, [8, 11]⟩,
   ⟨.or, [4, 8]⟩,
   ⟨.not, [12]⟩,
   ⟨.or, [3, 11]⟩,
   ⟨.and, [13, 15]⟩,
   ⟨.or, [5, 6]⟩,
   ⟨.or, [14, 16]⟩,
   ⟨.or, [17, 18]⟩]

def circ : Circuit := ⟨gates, 19⟩

lemma gates_ok :
    ∀ g ∈ gates, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧
      g.inputs.length ≤ 2 := by
  letI : DecidableEq GateOp := gateOpDecEq
  decide

lemma reads_back : ReadsBack 10 circ := by decide

lemma size_ok : circ.size ≤ 10 := by decide

end PEqualNP.Outside.L_meta_73171_aux

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
theorem PEqualNP.Outside.L_meta_73171 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24620263 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_73171_aux.circ,
    PEqualNP.Outside.L_meta_73171_aux.gates_ok,
    PEqualNP.Outside.L_meta_73171_aux.reads_back,
    PEqualNP.Outside.L_meta_73171_aux.size_ok, ?_⟩
  decide +kernel
