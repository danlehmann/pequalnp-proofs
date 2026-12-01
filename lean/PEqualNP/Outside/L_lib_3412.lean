import PEqualNP.Defs

/-- Signing the unread clauses of a three-literal CNF: a full signing of all clauses is never
satisfiable exactly when the formula restricted to the read clauses, with the signs the reading
fixed, is unsatisfiable. -/
theorem PEqualNP.Outside.L_lib_3412 :
    ∀ (m : ℕ) (scope : Fin m → Fin 3 → ℕ) (S : Finset (Fin m)) (sgn : Fin m → Fin 3 → Bool),
      (∀ τ : Fin m → Fin 3 → Bool, (∀ c ∈ S, τ c = sgn c) →
          ¬ PEqualNP.Search.Satisfiable
            ((List.finRange m).map (fun c => (List.finRange 3).map (fun p => (scope c p, τ c p))))) ↔
        ¬ PEqualNP.Search.Satisfiable
          (((List.finRange m).filter (fun c => decide (c ∈ S))).map
            (fun c => (List.finRange 3).map (fun p => (scope c p, sgn c p)))) := by
  intro m scope S sgn
  -- satisfiability only goes down along sub-lists of clauses
  have sub_sat : ∀ (φ ψ : PEqualNP.Search.CNF), (∀ c ∈ φ, c ∈ ψ) →
      PEqualNP.Search.Satisfiable ψ → PEqualNP.Search.Satisfiable φ := by
    intro φ ψ hsub ⟨σ, hσ⟩
    refine ⟨σ, ?_⟩
    simp only [PEqualNP.Search.CNF.eval, List.all_eq_true] at hσ ⊢
    exact fun c hc => hσ c (hsub c hc)
  -- every clause of the restricted family is a clause of any full signing agreeing on the reads
  have clauses_in : ∀ τ : Fin m → Fin 3 → Bool, (∀ c ∈ S, τ c = sgn c) →
      ∀ c ∈ ((List.finRange m).filter (fun c => decide (c ∈ S))).map
          (fun c => (List.finRange 3).map (fun p => (scope c p, sgn c p))),
        c ∈ (List.finRange m).map (fun c => (List.finRange 3).map (fun p => (scope c p, τ c p))) := by
    intro τ hτ c hc
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
    simp only [List.mem_filter, decide_eq_true_eq] at hd
    obtain ⟨_, hdS⟩ := hd
    refine List.mem_map.mpr ⟨d, List.mem_finRange d, ?_⟩
    rw [hτ d hdS]
  constructor
  · -- a satisfying assignment of the read part extends to a full signing
    intro h hB
    obtain ⟨σ, hσ⟩ := hB
    have hσ' : ∀ c ∈ ((List.finRange m).filter (fun c => decide (c ∈ S))).map
        (fun c => (List.finRange 3).map (fun p => (scope c p, sgn c p))),
        PEqualNP.Search.Clause.eval σ c = true := by
      simp only [PEqualNP.Search.CNF.eval, List.all_eq_true] at hσ
      exact hσ
    set τ : Fin m → Fin 3 → Bool := fun c p => if c ∈ S then sgn c p else σ (scope c p) with hτdef
    refine h τ ?_ ⟨σ, ?_⟩
    · intro c hc
      funext p
      simp only [hτdef, if_pos hc]
    · simp only [PEqualNP.Search.CNF.eval, List.all_eq_true]
      intro c hc
      obtain ⟨d, _, rfl⟩ := List.mem_map.mp hc
      by_cases hdS : d ∈ S
      · rw [show τ d = sgn d from by
            funext p; simp only [hτdef, if_pos hdS]]
        exact hσ' _ (List.mem_map.mpr ⟨d, List.mem_filter.mpr
          ⟨List.mem_finRange d, by simp only [decide_eq_true_eq]; exact hdS⟩, rfl⟩)
      · -- unread clause: the sign was copied from the assignment, so every literal is true
        simp only [PEqualNP.Search.Clause.eval, List.any_eq_true, PEqualNP.Search.Literal.eval,
          beq_iff_eq]
        exact ⟨(scope d 0, σ (scope d 0)),
          List.mem_map.mpr ⟨0, List.mem_finRange 0, by simp only [hτdef, if_neg hdS]⟩, rfl⟩
  · -- an unsatisfiable read part stays unsatisfiable under every agreeing full signing
    intro hB τ hτ hA
    exact hB (sub_sat _ _ (clauses_in τ hτ) hA)
