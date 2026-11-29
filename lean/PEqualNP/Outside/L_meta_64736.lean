import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64736

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[
  ⟨GateOp.or, [5, 6]⟩, ⟨GateOp.or, [10, 7]⟩, ⟨GateOp.or, [11, 8]⟩, ⟨GateOp.and, [2, 11]⟩,
  ⟨GateOp.and, [3, 12]⟩, ⟨GateOp.and, [0, 6]⟩, ⟨GateOp.and, [1, 7]⟩, ⟨GateOp.or, [5, 9]⟩,
  ⟨GateOp.and, [4, 17]⟩, ⟨GateOp.or, [13, 14]⟩, ⟨GateOp.or, [19, 15]⟩, ⟨GateOp.or, [20, 16]⟩,
  ⟨GateOp.or, [21, 18]⟩], 22⟩

theorem witness_mono : PEqualNP.MetaComplexity.Monotone2 witness := by
  simp [PEqualNP.MetaComplexity.Monotone2, witness]

theorem witness_reads : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 witness := by
  intro j hj i hi
  have hj13 : j < 13 := by simpa [witness] using hj
  interval_cases j <;> simp [witness, PEqualNP.MetaComplexity.NestedCover.gateAt] at hi ⊢ <;> omega

theorem witness_right : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18324610 (5 * i.val + j.val)) witness := by
  decide +kernel

end PEqualNP.Outside.L_meta_64736

theorem PEqualNP.Outside.L_meta_64736 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18324610 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_64736.witness, PEqualNP.Outside.L_meta_64736.witness_mono,
    PEqualNP.Outside.L_meta_64736.witness_reads, by decide, PEqualNP.Outside.L_meta_64736.witness_right⟩
