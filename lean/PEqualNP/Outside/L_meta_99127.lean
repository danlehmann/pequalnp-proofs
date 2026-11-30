import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_99127

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def Cmeta99127 : Circuit :=
  { gates := [
      { op := GateOp.and, inputs := [5, 4] },
      { op := GateOp.and, inputs := [1, 3] },
      { op := GateOp.and, inputs := [1, 6] },
      { op := GateOp.or, inputs := [4, 5] },
      { op := GateOp.or, inputs := [9, 3] },
      { op := GateOp.and, inputs := [3, 6] },
      { op := GateOp.and, inputs := [0, 2] },
      { op := GateOp.and, inputs := [0, 10] },
      { op := GateOp.or, inputs := [11, 12] },
      { op := GateOp.or, inputs := [13, 14] },
      { op := GateOp.or, inputs := [8, 15] },
      { op := GateOp.and, inputs := [0, 7] },
      { op := GateOp.not, inputs := [16, 16] },
      { op := GateOp.or, inputs := [17, 14] }
    ],
    output := 0 }

end PEqualNP.Outside.L_meta_99127

theorem PEqualNP.Outside.L_meta_99127 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k) ∧ ∃ i j : ℕ, i < 6 + C.size ∧ j < 6 + C.size ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD i false = (4878899596318047 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD j false = (18419907883922663584 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
  refine ⟨PEqualNP.Outside.L_meta_99127.Cmeta99127, ?_, ?_, ?_, 18, 19, ?_, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_99127.Cmeta99127]
  · decide
  · intro k g hk a ha
    have hkG : k < 14 := by
      have h := (List.getElem?_eq_some_iff.mp hk).1
      simpa [PEqualNP.Outside.L_meta_99127.Cmeta99127] using h
    interval_cases k <;> simp [PEqualNP.Outside.L_meta_99127.Cmeta99127] at hk <;> subst hk <;> simp at ha <;> omega
  · decide
  · decide
  · decide
  · decide
