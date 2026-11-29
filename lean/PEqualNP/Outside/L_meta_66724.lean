import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_66724

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[
  ⟨GateOp.or, [0, 4]⟩, ⟨GateOp.and, [6, 12]⟩, ⟨GateOp.and, [7, 1]⟩, ⟨GateOp.or, [1, 3]⟩,
  ⟨GateOp.or, [15, 2]⟩, ⟨GateOp.or, [16, 4]⟩, ⟨GateOp.and, [8, 17]⟩, ⟨GateOp.and, [9, 15]⟩,
  ⟨GateOp.or, [12, 5]⟩, ⟨GateOp.and, [10, 20]⟩, ⟨GateOp.and, [11, 20]⟩, ⟨GateOp.or, [13, 14]⟩,
  ⟨GateOp.or, [23, 18]⟩, ⟨GateOp.or, [24, 19]⟩, ⟨GateOp.or, [25, 21]⟩, ⟨GateOp.or, [26, 22]⟩], 27⟩

theorem witness_mono : PEqualNP.MetaComplexity.Monotone2 witness := by
  simp [PEqualNP.MetaComplexity.Monotone2, witness]

theorem witness_reads : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 witness := by
  intro j hj i hi
  have hj16 : j < 16 := by simpa [witness] using hj
  interval_cases j <;> simp [witness, PEqualNP.MetaComplexity.NestedCover.gateAt] at hi ⊢ <;> omega

theorem witness_right : PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 52431963057 (6 * i.val + j.val)) witness := by
  decide +kernel

end PEqualNP.Outside.L_meta_66724

theorem PEqualNP.Outside.L_meta_66724 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 52431963057 (6 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_66724.witness, PEqualNP.Outside.L_meta_66724.witness_mono,
    PEqualNP.Outside.L_meta_66724.witness_reads, by decide, PEqualNP.Outside.L_meta_66724.witness_right⟩
