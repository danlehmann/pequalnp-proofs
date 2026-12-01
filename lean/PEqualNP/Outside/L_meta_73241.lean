import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73241_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.NestedCover

def gates : List Gate :=
  [⟨.or, [3, 8]⟩,
   ⟨.or, [6, 10]⟩,
   ⟨.not, [8]⟩,
   ⟨.not, [4]⟩,
   ⟨.not, [9]⟩,
   ⟨.and, [11, 13]⟩,
   ⟨.or, [5, 15]⟩,
   ⟨.and, [14, 16]⟩,
   ⟨.and, [4, 12]⟩,
   ⟨.or, [17, 18]⟩]

def circ : Circuit := ⟨gates, 19⟩

lemma gates_ok :
    ∀ g ∈ gates, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧
      g.inputs.length ≤ 2 := by
  letI : DecidableEq GateOp := gateOpDecEq
  decide

lemma reads_back : ReadsBack 10 circ := by decide

lemma size_ok : circ.size ≤ 10 := by decide

end PEqualNP.Outside.L_meta_73241_aux

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
theorem PEqualNP.Outside.L_meta_73241 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24620395 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_73241_aux.circ,
    PEqualNP.Outside.L_meta_73241_aux.gates_ok,
    PEqualNP.Outside.L_meta_73241_aux.reads_back,
    PEqualNP.Outside.L_meta_73241_aux.size_ok, ?_⟩
  decide +kernel
