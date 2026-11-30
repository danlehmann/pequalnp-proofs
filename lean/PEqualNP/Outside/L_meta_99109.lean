import PEqualNP.Defs

-- Witness: an explicit fifteen-gate circuit whose wires nineteen and twenty carry the two tables.

namespace PEqualNP.Outside.L_meta_99109

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C99109 : Circuit :=
  { gates := [
      { op := GateOp.and, inputs := [3, 0] },
      { op := GateOp.and, inputs := [1, 0] },
      { op := GateOp.and, inputs := [2, 7] },
      { op := GateOp.and, inputs := [0, 5] },
      { op := GateOp.and, inputs := [5, 7] },
      { op := GateOp.and, inputs := [4, 2] },
      { op := GateOp.and, inputs := [4, 9] },
      { op := GateOp.and, inputs := [4, 6] },
      { op := GateOp.or, inputs := [11, 10] },
      { op := GateOp.or, inputs := [13, 14] },
      { op := GateOp.or, inputs := [8, 12] },
      { op := GateOp.or, inputs := [15, 16] },
      { op := GateOp.not, inputs := [17, 11] }
    ],
    output := 18 }

end PEqualNP.Outside.L_meta_99109

theorem PEqualNP.Outside.L_meta_99109 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧
      (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k) ∧
      ∃ i j : ℕ, i < 6 + C.size ∧ j < 6 + C.size ∧
        (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD i false =
          (361826698142908287 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) ∧
        (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD j false =
          (18084354425613189120 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
  refine ⟨PEqualNP.Outside.L_meta_99109.C99109, ?_, ?_, ?_, 18, 15, ?_, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_99109.C99109]
  · decide
  · intro k g hk a ha
    have hk13 : k < 13 := by
      have h := (List.getElem?_eq_some_iff.mp hk).1
      simpa [PEqualNP.Outside.L_meta_99109.C99109] using h
    interval_cases k <;> simp [PEqualNP.Outside.L_meta_99109.C99109] at hk <;> subst hk <;> simp at ha <;> omega
  · decide
  · decide
  · decide
  · decide
