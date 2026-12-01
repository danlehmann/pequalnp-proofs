import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_115586_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

/-- Nine gates. Wire 9 is the triangle `x0 && x3 && x1`; wire 14 is the
Hamiltonian-cycle function `(x0 x3 x5 x2) || (x0 x4 x5 x1) || (x1 x3 x4 x2)`. -/
def gates : List Gate :=
  [⟨.and, [0, 5]⟩,
   ⟨.and, [2, 3]⟩,
   ⟨.and, [0, 3]⟩,
   ⟨.and, [1, 8]⟩,
   ⟨.or, [6, 7]⟩,
   ⟨.and, [1, 4]⟩,
   ⟨.and, [6, 7]⟩,
   ⟨.and, [10, 11]⟩,
   ⟨.or, [12, 13]⟩]

def circ : Circuit := ⟨gates, 14⟩

lemma gates_ok :
    ∀ g ∈ gates, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧
      g.inputs.length ≤ 2 := by
  letI : DecidableEq GateOp := PEqualNP.MetaComplexity.NestedCover.gateOpDecEq
  decide

lemma size_ok : circ.size ≤ 9 := by decide

lemma inputs_bound : ∀ g ∈ circ.gates, ∀ a ∈ g.inputs, a < 14 := by decide

lemma reads_fin :
    ∀ (k : Fin 9) (a : Fin 14), a.val ∈ (circ.gates[k.val]).inputs → a.val < 6 + k.val := by
  decide

lemma reads_earlier :
    ∀ (k : ℕ) (g : Gate), circ.gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k := by
  intro k g hg a ha
  obtain ⟨hk, hgk⟩ := List.getElem?_eq_some_iff.mp hg
  have hlen : circ.gates.length = 9 := rfl
  have hk9 : k < 9 := by rw [← hlen]; exact hk
  have hmem : g ∈ circ.gates := by rw [← hgk]; exact List.getElem_mem hk
  have ha14 : a < 14 := inputs_bound g hmem a ha
  rw [← hgk] at ha
  exact reads_fin ⟨k, hk9⟩ ⟨a, ha14⟩ ha

end PEqualNP.Outside.L_meta_115586_aux

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
theorem PEqualNP.Outside.L_meta_115586 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 9 ∧ (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k) ∧ ∃ i j : ℕ, (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD i false = ((x 0 && x 3 && x 5 && x 2) || (x 0 && x 4 && x 5 && x 1) || (x 1 && x 3 && x 4 && x 2))) ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD j false = ((x 0 && x 3 && x 1))) := by
  refine ⟨PEqualNP.Outside.L_meta_115586_aux.circ,
    PEqualNP.Outside.L_meta_115586_aux.gates_ok,
    PEqualNP.Outside.L_meta_115586_aux.size_ok,
    PEqualNP.Outside.L_meta_115586_aux.reads_earlier,
    14, 9, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
