import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_99197_aux

open PEqualNP.CircuitLowerBounds

/-- Twenty-nine gates. For each line `l` of the Fano plane (points `l`, `l+1`, `l+3`) a gate
`M_l` is the OR of its three point wires, a gate `T_l` is `line_l && M_l`, and the top of the
circuit is the OR of the seven `T_l`. Gates 21 and 22 are the two nested AND gates that repeat
`T_0`: gate 21 is `T_0 && line_0`, gate 22 is `gate 21 && M_0`; both are `T_0` again, so gate 22
may stand in for `T_0` in the top OR. -/
def gates : List Gate :=
  [⟨.or, [0, 1]⟩,
   ⟨.or, [14, 3]⟩,
   ⟨.or, [1, 2]⟩,
   ⟨.or, [16, 4]⟩,
   ⟨.or, [2, 3]⟩,
   ⟨.or, [18, 5]⟩,
   ⟨.or, [3, 4]⟩,
   ⟨.or, [20, 6]⟩,
   ⟨.or, [4, 5]⟩,
   ⟨.or, [22, 0]⟩,
   ⟨.or, [5, 6]⟩,
   ⟨.or, [24, 1]⟩,
   ⟨.or, [6, 0]⟩,
   ⟨.or, [26, 2]⟩,
   ⟨.and, [7, 15]⟩,
   ⟨.and, [8, 17]⟩,
   ⟨.and, [9, 19]⟩,
   ⟨.and, [10, 21]⟩,
   ⟨.and, [11, 23]⟩,
   ⟨.and, [12, 25]⟩,
   ⟨.and, [13, 27]⟩,
   ⟨.and, [28, 7]⟩,
   ⟨.and, [35, 15]⟩,
   ⟨.or, [36, 29]⟩,
   ⟨.or, [37, 30]⟩,
   ⟨.or, [38, 31]⟩,
   ⟨.or, [39, 32]⟩,
   ⟨.or, [40, 33]⟩,
   ⟨.or, [41, 34]⟩]

def circ : Circuit := ⟨gates, 42⟩

lemma size_ok : circ.size ≤ 29 := by decide

lemma gates_ok : ∀ (k : ℕ) (g : Gate), circ.gates[k]? = some g →
    (g.op = GateOp.and ∨ g.op = GateOp.or) ∧
      ∃ x5 x6 : ℕ, g.inputs = [x5, x6] ∧ x5 ≠ x6 ∧ x5 < 14 + k ∧ x6 < 14 + k := by
  intro k g hg
  obtain ⟨hk, hgk⟩ := List.getElem?_eq_some_iff.mp hg
  have hlen : circ.gates.length = 29 := rfl
  rw [hlen] at hk
  have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨
      k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨
      k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 ∨ k = 24 ∨ k = 25 ∨ k = 26 ∨
      k = 27 ∨ k = 28 := by omega
  rcases hk' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [← hgk]
    exact ⟨Or.inr rfl, 0, 1, rfl, by decide, by decide, by decide⟩
  · rw [← hgk]
    exact ⟨Or.inr rfl, 14, 3, rfl, by decide, by decide, by decide⟩
  · rw [← hgk]
    exact ⟨Or.inr rfl, 1, 2, rfl, by decide, by decide, by decide⟩
  · rw [← hgk]
    exact ⟨Or.inr rfl, 16, 4, rfl, by decide, by decide, by decide⟩
  · rw [← hgk]
    exact ⟨Or.inr rfl, 2, 3, rfl, by decide, by decide, by decide⟩
  · rw [← hgk]
    exact ⟨Or.inr rfl, 18, 5, rfl, by decide, by decide, by decide⟩
  · rw [← hgk]
    exact ⟨Or.inr rfl, 3, 4, rfl, by decide, by decide, by decide⟩
  · rw [← hgk]
    exact ⟨Or.inr rfl, 20, 6, rfl, by decide, by decide, by decide⟩
  · rw [← hgk]
    exact ⟨Or.inr rfl, 4, 5, rfl, by decide, by decide, by decide⟩
  · rw [← hgk]
    exact ⟨Or.inr rfl, 22, 0, rfl, by decide, by decide, by decide⟩
  · rw [← hgk]
    exact ⟨Or.inr rfl, 5, 6, rfl, by decide, by decide, by decide⟩
  · rw [← hgk]
    exact ⟨Or.inr rfl, 24, 1, rfl, by decide, by decide, by decide⟩
  · rw [← hgk]
    exact ⟨Or.inr rfl, 6, 0, rfl, by decide, by decide, by decide⟩
  · rw [← hgk]
    exact ⟨Or.inr rfl, 26, 2, rfl, by decide, by decide, by decide⟩
  · rw [← hgk]
    exact ⟨Or.inl rfl, 7, 15, rfl, by decide, by decide, by decide⟩
  · rw [← hgk]
    exact ⟨Or.inl rfl, 8, 17, rfl, by decide, by decide, by decide⟩
  · rw [← hgk]
    exact ⟨Or.inl rfl, 9, 19, rfl, by decide, by decide, by decide⟩
  · rw [← hgk]
    exact ⟨Or.inl rfl, 10, 21, rfl, by decide, by decide, by decide⟩
  · rw [← hgk]
    exact ⟨Or.inl rfl, 11, 23, rfl, by decide, by decide, by decide⟩
  · rw [← hgk]
    exact ⟨Or.inl rfl, 12, 25, rfl, by decide, by decide, by decide⟩
  · rw [← hgk]
    exact ⟨Or.inl rfl, 13, 27, rfl, by decide, by decide, by decide⟩
  · rw [← hgk]
    exact ⟨Or.inl rfl, 28, 7, rfl, by decide, by decide, by decide⟩
  · rw [← hgk]
    exact ⟨Or.inl rfl, 35, 15, rfl, by decide, by decide, by decide⟩
  · rw [← hgk]
    exact ⟨Or.inr rfl, 36, 29, rfl, by decide, by decide, by decide⟩
  · rw [← hgk]
    exact ⟨Or.inr rfl, 37, 30, rfl, by decide, by decide, by decide⟩
  · rw [← hgk]
    exact ⟨Or.inr rfl, 38, 31, rfl, by decide, by decide, by decide⟩
  · rw [← hgk]
    exact ⟨Or.inr rfl, 39, 32, rfl, by decide, by decide, by decide⟩
  · rw [← hgk]
    exact ⟨Or.inr rfl, 40, 33, rfl, by decide, by decide, by decide⟩
  · rw [← hgk]
    exact ⟨Or.inr rfl, 41, 34, rfl, by decide, by decide, by decide⟩

def line (xs : List Bool) (l : ℕ) : Prop :=
  (xs.getD l false = true ∨ xs.getD ((l + 1) % 7) false = true) ∨
    xs.getD ((l + 3) % 7) false = true

def Dline (xs : List Bool) (l : ℕ) : Prop :=
  xs.getD (7 + l) false = true ∧ line xs l

def Dzero (xs : List Bool) : Prop :=
  ((xs.getD 7 false = true ∧ line xs 0) ∧ xs.getD 7 false = true) ∧ line xs 0

def P (xs : List Bool) : Prop :=
  ((((((Dzero xs ∨ Dline xs 1) ∨ Dline xs 2) ∨ Dline xs 3) ∨ Dline xs 4) ∨ Dline xs 5) ∨
    Dline xs 6)



lemma stage1 (xs : List Bool) (hx : xs.length = 14) : circ.eval xs = true ↔ P xs := by
  simp [P, Dzero, Dline, line, Circuit.eval, Circuit.wires, circ, gates, List.foldl, List.all,
    List.any, GateOp.eval, hx]

lemma P_iff (xs : List Bool) : P xs ↔ ∃ l : ℕ, l < 7 ∧ Dline xs l := by
  constructor
  · intro h
    refine h.elim ?_ (fun hk => ⟨6, by decide, hk⟩)
    intro h1
    refine h1.elim ?_ (fun hk => ⟨5, by decide, hk⟩)
    intro h2
    refine h2.elim ?_ (fun hk => ⟨4, by decide, hk⟩)
    intro h3
    refine h3.elim ?_ (fun hk => ⟨3, by decide, hk⟩)
    intro h4
    refine h4.elim ?_ (fun hk => ⟨2, by decide, hk⟩)
    intro h5
    refine h5.elim (fun h0 => ⟨0, by decide, h0.1.1⟩) (fun h1' => ⟨1, by decide, h1'⟩)
  · rintro ⟨l, hl, hD⟩
    have h7 : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 ∨ l = 5 ∨ l = 6 := by omega
    rcases h7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (⟨⟨hD, hD.1⟩, hD.2⟩))))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hD)))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hD))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr hD)))
    · exact Or.inl (Or.inl (Or.inr hD))
    · exact Or.inl (Or.inr hD)
    · exact Or.inr hD

lemma mem_line_nat (xs : List Bool) (l : ℕ) (hl : l < 7) :
    line xs l ↔
      ∃ p : ℕ, p < 7 ∧ (p = l ∨ p = (l + 1) % 7 ∨ p = (l + 3) % 7) ∧
        xs.getD p false = true := by
  constructor
  · intro h
    refine h.elim ?_ (fun h3 =>
      ⟨(l + 3) % 7, Nat.mod_lt _ (by decide), Or.inr (Or.inr rfl), h3⟩)
    intro h
    refine h.elim (fun h0 => ⟨l, hl, Or.inl rfl, h0⟩)
      (fun h1 => ⟨(l + 1) % 7, Nat.mod_lt _ (by decide), Or.inr (Or.inl rfl), h1⟩)
  · rintro ⟨p, hp, hm, hpp⟩
    rcases hm with h | h | h
    · rw [h] at hpp; exact Or.inl (Or.inl hpp)
    · rw [h] at hpp; exact Or.inl (Or.inr hpp)
    · rw [h] at hpp; exact Or.inr hpp

lemma step2 (xs : List Bool) :
    (∃ l : ℕ, l < 7 ∧ Dline xs l) ↔
      ∃ p l : ℕ, p < 7 ∧ l < 7 ∧ (p = l ∨ p = (l + 1) % 7 ∨ p = (l + 3) % 7) ∧
        xs.getD p false = true ∧ xs.getD (7 + l) false = true := by
  constructor
  · rintro ⟨l, hl, hM, hline⟩
    obtain ⟨p, hp, hm, hpp⟩ := (mem_line_nat xs l hl).mp hline
    exact ⟨p, l, hp, hl, hm, hpp, hM⟩
  · rintro ⟨p, l, hp, hl, hm, hpp, hM⟩
    exact ⟨l, hl, hM, (mem_line_nat xs l hl).mpr ⟨p, hp, hm, hpp⟩⟩

lemma ofFn_getD_fin (x : Fin 14 → Bool) (i : Fin 14) :
    (List.ofFn x).getD i.val false = x i := by
  rw [List.getD_eq_getElem _ _ (by simpa using i.isLt),
    List.getElem_ofFn (by simpa using i.isLt)]

lemma bridge (x : Fin 14 → Bool) :
    (∃ p l : ℕ, p < 7 ∧ l < 7 ∧ (p = l ∨ p = (l + 1) % 7 ∨ p = (l + 3) % 7) ∧
        (List.ofFn x).getD p false = true ∧ (List.ofFn x).getD (7 + l) false = true) ↔
      ∃ p l : Fin 7, (p = l ∨ p = l + 1 ∨ p = l + 3) ∧ x (Fin.castAdd 7 p) = true ∧
        x (Fin.natAdd 7 l) = true := by
  constructor
  · rintro ⟨p, l, hp, hl, hm, hpp, hpl⟩
    have hp14 : p < 14 := by omega
    have hl14 : 7 + l < 14 := by omega
    refine ⟨⟨p, hp⟩, ⟨l, hl⟩, ?_, ?_, ?_⟩
    · rcases hm with h | h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Or.inl (Fin.ext h))
      · exact Or.inr (Or.inr (Fin.ext h))
    · refine (_root_.Eq.trans (congrArg x (Fin.ext rfl)) ?_)
      exact (ofFn_getD_fin x ⟨p, hp14⟩).symm.trans hpp
    · refine (_root_.Eq.trans (congrArg x (Fin.ext rfl)) ?_)
      exact (ofFn_getD_fin x ⟨7 + l, hl14⟩).symm.trans hpl
  · rintro ⟨p, l, hm, hp, hl⟩
    have hp14 : p.val < 14 := by omega
    have hl14 : 7 + l.val < 14 := by omega
    refine ⟨p.val, l.val, p.isLt, l.isLt, ?_, ?_, ?_⟩
    · rcases hm with h | h | h
      · exact Or.inl (congrArg Fin.val h)
      · exact Or.inr (Or.inl (congrArg Fin.val h))
      · exact Or.inr (Or.inr (congrArg Fin.val h))
    · refine (_root_.Eq.trans (ofFn_getD_fin x ⟨p.val, hp14⟩) ?_)
      refine (_root_.Eq.trans (congrArg x (Fin.ext rfl)).symm ?_)
      exact hp
    · refine (_root_.Eq.trans (ofFn_getD_fin x ⟨7 + l.val, hl14⟩) ?_)
      refine (_root_.Eq.trans (congrArg x (Fin.ext rfl)).symm ?_)
      exact hl

lemma stage2 (xs : List Bool) (hx : xs.length = 14) : P xs ↔
    ∃ p l : ℕ, p < 7 ∧ l < 7 ∧ (p = l ∨ p = (l + 1) % 7 ∨ p = (l + 3) % 7) ∧
      xs.getD p false = true ∧ xs.getD (7 + l) false = true := by
  refine (P_iff xs).trans (step2 xs)

lemma eval_aux (x : Fin 14 → Bool) : circ.eval (List.ofFn x) = true ↔
    ∃ p l : Fin 7, (p = l ∨ p = l + 1 ∨ p = l + 3) ∧ x (Fin.castAdd 7 p) = true ∧
      x (Fin.natAdd 7 l) = true := by
  refine (stage1 (List.ofFn x) (by simp)).trans ?_
  refine (stage2 (List.ofFn x) (by simp)).trans ?_
  exact bridge x


lemma eval_ok : ∀ x : Fin 14 → Bool,
    circ.eval (List.ofFn x) = Bool.true ↔
      ∃ (x3 : Fin (7 : ℕ)) (x4 : Fin (7 : ℕ)),
        (x3 = x4 ∨ x3 = x4 + (1 : Fin (7 : ℕ)) ∨ x3 = x4 + (3 : Fin (7 : ℕ))) ∧
          x (Fin.castAdd (7 : ℕ) x3) = Bool.true ∧ x (Fin.natAdd (7 : ℕ) x4) = Bool.true := by
  intro x
  exact eval_aux x

end PEqualNP.Outside.L_meta_99197_aux

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem PEqualNP.Outside.L_meta_99197 :
  ∃ (x1 : PEqualNP.CircuitLowerBounds.Circuit), x1.size ≤ (29 : ℕ) ∧ (∀ (x2 : ℕ) (x3 : PEqualNP.CircuitLowerBounds.Gate), x1.gates[x2]? = Option.some x3 → (x3.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ x3.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ ∃ (x5 : ℕ) (x6 : ℕ), x3.inputs = [x5, x6] ∧ x5 ≠ x6 ∧ x5 < (14 : ℕ) + x2 ∧ x6 < (14 : ℕ) + x2) ∧ (∀ (x2 : Fin (14 : ℕ) → Bool), x1.eval (List.ofFn x2) = Bool.true ↔ ∃ (x3 : Fin (7 : ℕ)) (x4 : Fin (7 : ℕ)), (x3 = x4 ∨ x3 = x4 + (1 : Fin (7 : ℕ)) ∨ x3 = x4 + (3 : Fin (7 : ℕ))) ∧ x2 (Fin.castAdd (7 : ℕ) x3) = Bool.true ∧ x2 (Fin.natAdd (7 : ℕ) x4) = Bool.true) ∧ ∃ (x2 : ℕ) (x3 : ℕ), (PEqualNP.EdgeOwnership.InCone (14 : ℕ) x1 x2 x3 ∨ PEqualNP.EdgeOwnership.InCone (14 : ℕ) x1 x3 x2) ∧ (PEqualNP.MetaComplexity.NestedCover.gateAt x1 x2).op = PEqualNP.CircuitLowerBounds.GateOp.and ∧ ((14 : ℕ) + x2 = x1.output ∨ PEqualNP.EdgeOwnership.InCone (14 : ℕ) x1 x2 (x1.output - (14 : ℕ))) ∧ PEqualNP.EdgeOwnership.gateVal (14 : ℕ) x1 x2 (PEqualNP.EdgeOwnership.pairInput (0 : Fin (14 : ℕ)) (7 : Fin (14 : ℕ))) = Bool.true ∧ (∀ (x4 : Fin (2 : ℕ)), PEqualNP.CleanedNonEdge.wireVal (14 : ℕ) x1 (PEqualNP.TopForm.opnd x1 x2 x4) (PEqualNP.EdgeOwnership.pairInput (0 : Fin (14 : ℕ)) (0 : Fin (14 : ℕ))) = Bool.false) ∧ (PEqualNP.MetaComplexity.NestedCover.gateAt x1 x3).op = PEqualNP.CircuitLowerBounds.GateOp.and ∧ ((14 : ℕ) + x3 = x1.output ∨ PEqualNP.EdgeOwnership.InCone (14 : ℕ) x1 x3 (x1.output - (14 : ℕ))) ∧ PEqualNP.EdgeOwnership.gateVal (14 : ℕ) x1 x3 (PEqualNP.EdgeOwnership.pairInput (0 : Fin (14 : ℕ)) (7 : Fin (14 : ℕ))) = Bool.true ∧ ∀ (x4 : Fin (2 : ℕ)), PEqualNP.CleanedNonEdge.wireVal (14 : ℕ) x1 (PEqualNP.TopForm.opnd x1 x3 x4) (PEqualNP.EdgeOwnership.pairInput (7 : Fin (14 : ℕ)) (7 : Fin (14 : ℕ))) = Bool.false := by
  refine ⟨PEqualNP.Outside.L_meta_99197_aux.circ,
    PEqualNP.Outside.L_meta_99197_aux.size_ok,
    PEqualNP.Outside.L_meta_99197_aux.gates_ok,
    PEqualNP.Outside.L_meta_99197_aux.eval_ok,
    21, 22, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
