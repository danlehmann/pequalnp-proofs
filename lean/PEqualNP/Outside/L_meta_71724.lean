import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_71724_aux

open PEqualNP.CircuitLowerBounds

/-- Thirteen gates for table `20494791` on the one-row-one-column inputs. -/
def witness : Circuit :=
  ⟨[
    ⟨.or, [6, 7]⟩,
    ⟨.or, [10, 5]⟩,
    ⟨.or, [10, 8]⟩,
    ⟨.or, [5, 9]⟩,
    ⟨.or, [13, 6]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.and, [0, 11]⟩,
    ⟨.and, [15, 12]⟩,
    ⟨.and, [3, 13]⟩,
    ⟨.and, [4, 14]⟩,
    ⟨.or, [16, 17]⟩,
    ⟨.or, [20, 18]⟩,
    ⟨.or, [21, 19]⟩
  ], 22⟩

end PEqualNP.Outside.L_meta_71724_aux

open PEqualNP.Outside.L_meta_71724_aux PEqualNP.MetaComplexity PEqualNP.Represents in
theorem PEqualNP.Outside.L_meta_71724 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.FanInTwo C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
      C.size ≤ 14 ∧
      PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) =>
        Nat.testBit 20494791 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, ?_, ?_⟩
  · simp [FanInTwo, witness]
  · unfold NestedCover.ReadsBack
    decide +kernel
  · decide
  · unfold Represents.Represents
    decide +kernel
