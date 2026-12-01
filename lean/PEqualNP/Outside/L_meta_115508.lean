import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_115508

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def table : ℕ :=
  ((3119268011048 * 10^13 + 8192303321850) * 10^13 + 5967680399528)

def C : Circuit :=
  { gates := [
      { op := GateOp.and, inputs := [2, 3] },
      { op := GateOp.and, inputs := [5, 6] },
      { op := GateOp.or, inputs := [8, 4] },
      { op := GateOp.and, inputs := [7, 9] },
      { op := GateOp.or, inputs := [1, 5] },
      { op := GateOp.and, inputs := [6, 9] },
      { op := GateOp.or, inputs := [2, 12] },
      { op := GateOp.and, inputs := [10, 1] },
      { op := GateOp.or, inputs := [14, 0] },
      { op := GateOp.or, inputs := [11, 13] },
      { op := GateOp.and, inputs := [16, 15] }
    ],
    output := 17 }

lemma vectorSeven (x : Fin 7 → Bool) : x = ![x 0, x 1, x 2, x 3, x 4, x 5, x 6] := by
  funext i
  fin_cases i <;> rfl

lemma equalSeven {f g : (Fin 7 → Bool) → Bool}
    (h : ∀ a b c d e v w : Bool, f ![a, b, c, d, e, v, w] = g ![a, b, c, d, e, v, w]) : f = g := by
  funext x
  rw [vectorSeven x]
  exact h (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6)

theorem main : HasCircuitSize 7 (fun x : Fin 7 → Bool => table.testBit (tableIndex x)) 11 := by
  refine ⟨C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · have eq : (fun x : Fin 7 → Bool => C.eval (List.ofFn x)) = (fun x : Fin 7 → Bool => table.testBit (tableIndex x)) :=
      equalSeven (by decide)
    exact congrFun eq

end PEqualNP.Outside.L_meta_115508

theorem PEqualNP.Outside.L_meta_115508 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (PEqualNP.Outside.L_meta_115508.table : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  PEqualNP.Outside.L_meta_115508.main
