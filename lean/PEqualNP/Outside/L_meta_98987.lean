import PEqualNP.Defs

-- Witness: an explicit fifteen-gate circuit whose wires nineteen and twenty carry the two tables.

namespace PEqualNP.Outside.L_meta_98987

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C98987 : Circuit :=
  { gates := [
      { op := GateOp.and, inputs := [3, 5] },
      { op := GateOp.and, inputs := [0, 6] },
      { op := GateOp.and, inputs := [2, 5] },
      { op := GateOp.or, inputs := [1, 8] },
      { op := GateOp.and, inputs := [2, 3] },
      { op := GateOp.and, inputs := [4, 9] },
      { op := GateOp.or, inputs := [7, 8] },
      { op := GateOp.or, inputs := [0, 11] },
      { op := GateOp.and, inputs := [0, 10] },
      { op := GateOp.or, inputs := [6, 14] },
      { op := GateOp.and, inputs := [1, 12] },
      { op := GateOp.and, inputs := [4, 15] },
      { op := GateOp.or, inputs := [16, 17] },
      { op := GateOp.not, inputs := [18, 0] },
      { op := GateOp.or, inputs := [10, 13] }
    ],
    output := 19 }

end PEqualNP.Outside.L_meta_98987

theorem PEqualNP.Outside.L_meta_98987 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 15 ∧ (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k) ∧ ∃ i j : ℕ, i < 6 + C.size ∧ j < 6 + C.size ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD i false = (17793668865851391 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD j false = (18374399142046661290 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
  refine ⟨PEqualNP.Outside.L_meta_98987.C98987, ?_, ?_, ?_, 19, 20, ?_, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_98987.C98987]
  · decide
  · intro k g hk a ha
    have hk15 : k < 15 := by
      have h := (List.getElem?_eq_some_iff.mp hk).1
      simpa [PEqualNP.Outside.L_meta_98987.C98987] using h
    interval_cases k <;> simp [PEqualNP.Outside.L_meta_98987.C98987] at hk <;> subst hk <;> simp at ha <;> omega
  · decide
  · decide
  · decide
  · decide
