import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_114380

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def table : ℕ :=
  ((3402771705834 * 10^13 + 2429760898608) * 10^13 + 3653184389120)

def C : Circuit :=
  { gates := [
      { op := GateOp.and, inputs := [4, 0] },
      { op := GateOp.and, inputs := [2, 1] },
      { op := GateOp.and, inputs := [4, 8] },
      { op := GateOp.and, inputs := [5, 3] },
      { op := GateOp.or, inputs := [2, 3] },
      { op := GateOp.and, inputs := [4, 11] },
      { op := GateOp.or, inputs := [12, 10] },
      { op := GateOp.or, inputs := [7, 1] },
      { op := GateOp.and, inputs := [10, 9] },
      { op := GateOp.or, inputs := [15, 6] },
      { op := GateOp.and, inputs := [14, 5] },
      { op := GateOp.or, inputs := [13, 17] },
      { op := GateOp.and, inputs := [18, 16] }
    ],
    output := 19 }

lemma vectorSeven (x : Fin 7 → Bool) : x = ![x 0, x 1, x 2, x 3, x 4, x 5, x 6] := by
  funext i
  fin_cases i <;> rfl

lemma equalSeven {f g : (Fin 7 → Bool) → Bool}
    (h : ∀ a b c d e v w : Bool, f ![a, b, c, d, e, v, w] = g ![a, b, c, d, e, v, w]) : f = g := by
  funext x
  rw [vectorSeven x]
  exact h (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6)

theorem main : HasCircuitSize 7 (fun x : Fin 7 → Bool => table.testBit (tableIndex x)) 13 := by
  refine ⟨C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · have eq : (fun x : Fin 7 → Bool => C.eval (List.ofFn x)) = (fun x : Fin 7 → Bool => table.testBit (tableIndex x)) :=
      equalSeven (by decide)
    exact congrFun eq

end PEqualNP.Outside.L_meta_114380

theorem PEqualNP.Outside.L_meta_114380 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (PEqualNP.Outside.L_meta_114380.table : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  PEqualNP.Outside.L_meta_114380.main
