import PEqualNP.Defs
import PEqualNP.Library.Helpers.Replay

theorem PEqualNP.Outside.L_meta_81052 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.Monotone2 C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
    C.size ≤ 17 ∧
    PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 18086292963 (6 * i.val + j.val)) C := by
  let C : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 4]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 3]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 13]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 11]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 8]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 9]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 15]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [15, 16]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 14]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [10, 12]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [19, 21]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 12]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [18, 20]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 23]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [17, 22]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [25, 26]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [24, 27]⟩], 28⟩
  refine ⟨C, ?_, ?_, ?_, ?_⟩
  · exact PEqualNP.Library.Helpers.Replay.monotone2B_sound (C := C) (by decide +kernel)
  · intro j hj i hi
    have hj17 : j < 17 := by simpa [C] using hj
    interval_cases j <;>
      simp [C, PEqualNP.MetaComplexity.NestedCover.gateAt] at hi ⊢ <;> omega
  · decide +kernel
  · decide +kernel
