import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7058_aux

abbrev code (x : Fin 6 → Bool) : Nat := ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0

abbrev bit (x : Fin 6 → Bool) : Bool :=
  Nat.testBit (2662955981 + 3668420656 * 4294967296) (code x)

abbrev inC (c : Fin 6 → Fin 3) (x : Fin 6 → Bool) : Prop :=
  ∀ i : Fin 6, c i = (2 : Fin 3) ∨ c i = (if x i then (1 : Fin 3) else 0)

abbrev agr (x y : Fin 6 → Bool) : Fin 6 → Fin 3 :=
  fun i => if x i = y i then (if x i then (1 : Fin 3) else 0) else 2

abbrev pt (v : Nat) : Fin 6 → Bool := fun i => Nat.testBit v i.val

abbrev codeList (a : Fin 15) : Nat :=
  ([2, 8, 14, 16, 19, 21, 25, 26, 28, 36, 43, 45, 49, 50, 62] : List Nat).getD a.val 0

abbrev p (a : Fin 15) : Fin 6 → Bool := pt (codeList a)

lemma inh : ∀ a : Fin 15, bit (p a) = true := by decide

set_option maxRecDepth 10000 in
lemma pairh : ∀ a b : Fin 15, a ≠ b →
    ∃ z : Fin 6 → Bool, inC (agr (p a) (p b)) z ∧ bit z = false := by decide

lemma inC_agr_pt (ci : Fin 3) (xi yi zi : Bool)
    (h1 : ci = (2 : Fin 3) ∨ ci = (if xi then (1 : Fin 3) else 0))
    (h2 : ci = (2 : Fin 3) ∨ ci = (if yi then (1 : Fin 3) else 0))
    (h3 : (if xi = yi then (if xi then (1 : Fin 3) else 0) else 2) = (2 : Fin 3) ∨
      (if xi = yi then (if xi then (1 : Fin 3) else 0) else 2) = (if zi then (1 : Fin 3) else 0)) :
    ci = (2 : Fin 3) ∨ ci = (if zi then (1 : Fin 3) else 0) := by
  revert h1 h2 h3
  fin_cases ci <;> cases xi <;> cases yi <;> cases zi <;> simp_all

lemma inC_agr {c : Fin 6 → Fin 3} {x y z : Fin 6 → Bool}
    (hx : inC c x) (hy : inC c y) (hz : inC (agr x y) z) : inC c z := by
  intro i
  have hz' := hz i
  simp only [agr] at hz'
  exact inC_agr_pt (c i) (x i) (y i) (z i) (hx i) (hy i) hz'

lemma cube_le_one {c : Fin 6 → Fin 3} (hc : ∀ z : Fin 6 → Bool, inC c z → bit z = true)
    {a b : Fin 15} (ha : inC c (p a)) (hb : inC c (p b)) : a = b := by
  by_contra hne
  obtain ⟨z, hz, hzb⟩ := pairh a b hne
  have hzc : inC c z := inC_agr ha hb hz
  have htrue : bit z = true := hc z hzc
  exfalso
  have : (true : Bool) = false := by simpa [htrue] using hzb
  exact (by decide : (true : Bool) ≠ false) this

end PEqualNP.Outside.L_lib_7058_aux

open PEqualNP.Outside.L_lib_7058_aux in
theorem PEqualNP.Outside.L_lib_7058 :
    ¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0;
       ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool,
         (Nat.testBit ((2662955981 : Nat) + (3668420656 : Nat) * 4294967296) (code x) = true ↔
           ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) := by
  intro h
  obtain ⟨cover, hcard, hcov⟩ := h
  have hcov' : ∀ x : Fin 6 → Bool, bit x = true ↔ ∃ c ∈ cover, inC c x := by
    intro x
    exact hcov x
  have hcont : ∀ c ∈ cover, ∀ z : Fin 6 → Bool, inC c z → bit z = true := by
    intro c hc z hz
    exact (hcov' z).mpr ⟨c, hc, hz⟩
  have hcovI : ∀ a : Fin 15, ∃ c ∈ cover, inC c (p a) := by
    intro a
    exact (hcov' (p a)).mp (inh a)
  classical
  let g : Fin 15 → (Fin 6 → Fin 3) := fun a => Classical.choose (hcovI a)
  have hfac : ∀ a : Fin 15, g a ∈ cover ∧ inC (g a) (p a) := by
    intro a
    exact Classical.choose_spec (hcovI a)
  have hmap : Set.MapsTo g ((Finset.univ : Finset (Fin 15)) : Set (Fin 15)) (cover : Set (Fin 6 → Fin 3)) := by
    intro a _
    exact (hfac a).1
  have hinj : ((Finset.univ : Finset (Fin 15)) : Set (Fin 15)).InjOn g := by
    intro a ha b hb hxy
    have hca : inC (g a) (p a) := (hfac a).2
    have hcb : inC (g a) (p b) := by rw [hxy]; exact (hfac b).2
    exact cube_le_one (hcont (g a) ((hmap (show a ∈ (Finset.univ : Finset (Fin 15)) by simp)))) hca hcb
  have hlecard : (Finset.univ : Finset (Fin 15)).card ≤ cover.card :=
    Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin 15))) (t := cover) g hmap hinj
  have huniv : (Finset.univ : Finset (Fin 15)).card = 15 := by simp
  omega
