import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74853_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

/-- A 20-gate AND/OR/NOT circuit for the side-five table 28106215. -/
def circuit : Circuit := ⟨[
  ⟨.and, [4, 7]⟩,
  ⟨.and, [3, 7]⟩,
  ⟨.and, [0, 6]⟩,
  ⟨.and, [0, 8]⟩,
  ⟨.or, [11, 13]⟩,
  ⟨.or, [1, 7]⟩,
  ⟨.and, [2, 8]⟩,
  ⟨.or, [0, 16]⟩,
  ⟨.or, [15, 17]⟩,
  ⟨.or, [14, 16]⟩,
  ⟨.and, [2, 11]⟩,
  ⟨.and, [9, 18]⟩,
  ⟨.or, [5, 7]⟩,
  ⟨.and, [3, 6]⟩,
  ⟨.and, [4, 22]⟩,
  ⟨.or, [23, 24]⟩,
  ⟨.or, [19, 21]⟩,
  ⟨.or, [25, 26]⟩,
  ⟨.not, [27]⟩,
  ⟨.or, [12, 28]⟩], 29⟩

end PEqualNP.Outside.L_meta_74853_aux

open PEqualNP.Outside.L_meta_74853_aux PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem PEqualNP.Outside.L_meta_74853 :
  ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
    C.size ≤ 20 ∧
    PEqualNP.Represents.Represents
      (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 28106215 (5 * i.val + j.val)) C := by
  refine ⟨circuit, ?_, ?_, ?_, ?_⟩
  · simp [FanInTwo, circuit]
  · decide +kernel
  · decide +kernel
  · decide +kernel
