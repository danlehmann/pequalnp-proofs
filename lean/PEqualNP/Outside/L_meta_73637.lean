import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73637_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.NestedCover

/-- Wires `0..4` are the row one-hot `r0..r4`, wires `5..9` the column one-hot `c0..c4`.
The circuit computes `(r1 || r2 || !c3) && (r3 || r4 || !c4)`: on one row and one column it is
false exactly on `c3` with row in `{0,3,4}` and on `c4` with row in `{0,1,2}`, which is the
zero set of table `24886759`. -/
def gates : List Gate :=
  [⟨.or, [1, 2]⟩,
   ⟨.or, [3, 4]⟩,
   ⟨.not, [8]⟩,
   ⟨.not, [9]⟩,
   ⟨.or, [10, 12]⟩,
   ⟨.or, [11, 13]⟩,
   ⟨.and, [14, 15]⟩]

/-- The witness circuit, output wire `16`. -/
def circ : Circuit := ⟨gates, 16⟩

lemma gates_ok :
    ∀ g ∈ gates, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧
      g.inputs.length ≤ 2 := by
  letI : DecidableEq GateOp := gateOpDecEq
  decide

lemma reads_back : ReadsBack 10 circ := by
  decide

lemma size_ok : circ.size ≤ 7 := by decide

end PEqualNP.Outside.L_meta_73637_aux

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
theorem PEqualNP.Outside.L_meta_73637 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.FanInTwo C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
      C.size ≤ 7 ∧
      PEqualNP.Represents.Represents
        (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24886759 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_73637_aux.circ,
    PEqualNP.Outside.L_meta_73637_aux.gates_ok,
    PEqualNP.Outside.L_meta_73637_aux.reads_back,
    PEqualNP.Outside.L_meta_73637_aux.size_ok, ?_⟩
  decide +kernel
