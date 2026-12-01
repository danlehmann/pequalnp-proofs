import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_115640_aux

open scoped Classical

/-- The relation the statement's graph is built from. -/
def rel (a b : Fin 42) : Prop :=
  (a : ℕ) < 21 ∧ 21 ≤ (b : ℕ) ∧ ((b : ℕ) + 21 - (a : ℕ)) % 21 ∈ [0, 5, 7, 17, 20]

/-- The 42-vertex graph of the statement. -/
def G : SimpleGraph (Fin 42) := SimpleGraph.fromRel rel

/-- The 21 left vertices; every edge meets one of them. -/
def T : Finset (Fin 42) := Finset.univ.filter (fun v => (v : ℕ) < 21)

lemma T_card : T.card = 21 := by decide

lemma T_mem : ∀ v : Fin 42, v ∈ T ↔ (v : ℕ) < 21 := by
  intro v
  simp [T]

lemma cover : ∀ x y : Fin 42, G.Adj x y → x ∈ T ∨ y ∈ T := by
  intro x y h
  simp only [G, SimpleGraph.fromRel_adj] at h
  obtain ⟨-, hrel | hrel⟩ := h
  · exact Or.inl ((T_mem x).mpr hrel.1)
  · exact Or.inr ((T_mem y).mpr hrel.1)

lemma minimal :
    ∀ T' ⊆ T, (∀ x y : Fin 42, G.Adj x y → x ∈ T' ∨ y ∈ T') → T ⊆ T' := by
  intro T' hsub hcov x hx
  have hx21 : (x : ℕ) < 21 := (T_mem x).mp hx
  set y : Fin 42 := ⟨21 + (x : ℕ), by omega⟩ with hy
  have hyv : (y : ℕ) = 21 + (x : ℕ) := rfl
  have hadj : G.Adj x y := by
    simp only [G, SimpleGraph.fromRel_adj]
    constructor
    · intro hxy
      have hv : (x : ℕ) = (y : ℕ) := by
        have := congrArg Fin.val hxy
        exact this
      omega
    · left
      refine ⟨hx21, by omega, ?_⟩
      have hmod : ((y : ℕ) + 21 - (x : ℕ)) = 42 := by omega
      rw [hmod]
      decide
  rcases hcov x y hadj with hxT' | hyT'
  · exact hxT'
  · exfalso
    have hyT : (y : ℕ) < 21 := (T_mem y).mp (hsub hyT')
    omega

end PEqualNP.Outside.L_meta_115640_aux

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
theorem PEqualNP.Outside.L_meta_115640 :
    ∃ T : Finset (Fin 42), T.card = 21 ∧
  (∀ x y : Fin 42, (SimpleGraph.fromRel fun (a b : Fin 42) => (a : ℕ) < 21 ∧ 21 ≤ (b : ℕ) ∧ ((b : ℕ) + 21 - (a : ℕ)) % 21 ∈ [0, 5, 7, 17, 20]).Adj x y → x ∈ T ∨ y ∈ T) ∧
  ∀ T' ⊆ T, (∀ x y : Fin 42, (SimpleGraph.fromRel fun (a b : Fin 42) => (a : ℕ) < 21 ∧ 21 ≤ (b : ℕ) ∧ ((b : ℕ) + 21 - (a : ℕ)) % 21 ∈ [0, 5, 7, 17, 20]).Adj x y → x ∈ T' ∨ y ∈ T') → T ⊆ T' := by
  refine ⟨PEqualNP.Outside.L_meta_115640_aux.T,
    PEqualNP.Outside.L_meta_115640_aux.T_card, ?_, ?_⟩
  · exact PEqualNP.Outside.L_meta_115640_aux.cover
  · exact PEqualNP.Outside.L_meta_115640_aux.minimal
