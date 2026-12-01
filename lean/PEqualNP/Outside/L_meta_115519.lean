import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_115519

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def table : ℕ :=
  ((3402823669209 * 10^13 + 3845875938168) * 10^13 + 5141887778816)

def C : Circuit :=
  { gates := [
      { op := GateOp.and, inputs := [0, 3] },
      { op := GateOp.and, inputs := [5, 4] },
      { op := GateOp.or, inputs := [5, 3] },
      { op := GateOp.or, inputs := [7, 1] },
      { op := GateOp.or, inputs := [9, 4] },
      { op := GateOp.and, inputs := [6, 11] },
      { op := GateOp.or, inputs := [10, 2] },
      { op := GateOp.and, inputs := [8, 13] },
      { op := GateOp.or, inputs := [12, 14] }
    ],
    output := 15 }

lemma vectorSeven (x : Fin 7 → Bool) : x = ![x 0, x 1, x 2, x 3, x 4, x 5, x 6] := by
  funext i
  fin_cases i <;> rfl

lemma equalSeven {f g : (Fin 7 → Bool) → Bool}
    (h : ∀ a b c d e v w : Bool, f ![a, b, c, d, e, v, w] = g ![a, b, c, d, e, v, w]) : f = g := by
  funext x
  rw [vectorSeven x]
  exact h (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6)

theorem main :
    ∃ C : Circuit, FanInTwo C ∧ C.size ≤ 9 ∧
      ∀ x : Fin 7 → Bool,
        C.eval (List.ofFn x) = Nat.testBit 340282366920938458759381685141887778816 (tableIndex x) := by
  refine ⟨C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · have eq : (fun x : Fin 7 → Bool => C.eval (List.ofFn x)) = (fun x : Fin 7 → Bool => Nat.testBit 340282366920938458759381685141887778816 (tableIndex x)) :=
      equalSeven (by decide)
    exact congrFun eq

end PEqualNP.Outside.L_meta_115519

theorem PEqualNP.Outside.L_meta_115519 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 9 ∧
        ∀ x : Fin 7 → Bool,
          C.eval (List.ofFn x) =
            Nat.testBit 340282366920938458759381685141887778816 (PEqualNP.MetaComplexity.tableIndex x) :=
  PEqualNP.Outside.L_meta_115519.main
