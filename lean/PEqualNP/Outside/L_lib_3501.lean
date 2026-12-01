import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3501

def swap {b : Nat} (p : Fin b → Bool) : Fin b → Bool := fun i => !p i
def SwapClosed {b : Nat} (R : Finset (Fin b → Bool)) : Prop := ∀ p ∈ R, swap p ∈ R
def bit (k : Nat) (v : Bool) : ZMod k := if v then 1 else 0
def InHull {b : Nat} (k : Nat) (R : Finset (Fin b → Bool)) (x : Fin b → Bool) : Prop :=
  ∃ c : (Fin b → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
noncomputable def hull {b : Nat} (k : Nat) (R : Finset (Fin b → Bool)) : Finset (Fin b → Bool) :=
  @Finset.filter (Fin b → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x)) Finset.univ

lemma swap_swap {b : Nat} (p : Fin b → Bool) : swap (swap p) = p := by
  funext i; simp [swap]

lemma swap_inj {b : Nat} {p q : Fin b → Bool} (h : swap p = swap q) : p = q := by
  funext i
  have hi := congrFun h i
  simpa [swap] using hi

lemma bit_neg (k : Nat) (v : Bool) : bit k (!v) = 1 - bit k v := by
  cases v <;> simp [bit]

lemma sum_swap {b : Nat} {R : Finset (Fin b → Bool)} (hR : SwapClosed R)
    {M : Type} [AddCommMonoid M] (f : (Fin b → Bool) → M) :
    ∑ q ∈ R, f (swap q) = ∑ p ∈ R, f p := by
  refine Finset.sum_bij (fun q _ => swap q) ?_ ?_ ?_ ?_
  · intro q hq; exact hR q hq
  · intro a ha b hb hab; exact swap_inj hab
  · intro y hy; refine ⟨swap y, hR y hy, ?_⟩; exact swap_swap y
  · intro q hq; rfl

theorem PEqualNP.Outside.L_lib_3501 : ∀ (b m : Nat),
  let swap : (Fin b → Bool) → (Fin b → Bool) := fun p i => !p i
  let SwapClosed : Finset (Fin b → Bool) → Prop := fun R => ∀ p ∈ R, swap p ∈ R
  let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
  let InHull : (k : Nat) → Finset (Fin b → Bool) → (Fin b → Bool) → Prop := fun k R x =>
    ∃ c : (Fin b → Bool) → ZMod k,
      (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
  let hull : (k : Nat) → Finset (Fin b → Bool) → Finset (Fin b → Bool) := fun k R =>
    @Finset.filter (Fin b → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
      Finset.univ
  ∀ R : Finset (Fin b → Bool), SwapClosed R → SwapClosed (hull m R) := by
  intro b m
  change ∀ R : Finset (Fin b → Bool), SwapClosed R → SwapClosed (hull m R)
  intro R hR x hx
  simp only [SwapClosed, hull] at hR hx ⊢
  rw [@Finset.mem_filter (Fin b → Bool) (fun y => InHull m R y) (fun y => Classical.propDecidable (InHull m R y)) Finset.univ x] at hx
  obtain ⟨-, hIn⟩ := hx
  obtain ⟨c, hsum, hbits⟩ := hIn
  rw [@Finset.mem_filter (Fin b → Bool) (fun y => InHull m R y) (fun y => Classical.propDecidable (InHull m R y)) Finset.univ (swap x)]
  refine ⟨Finset.mem_univ _, ?_⟩
  refine ⟨fun q => c (swap q), ?_, ?_⟩
  · rw [sum_swap hR (fun p => c p)]; exact hsum
  · intro i
    calc ∑ q ∈ R, c (swap q) * bit m (q i)
        = ∑ p ∈ R, c p * bit m (swap p i) := by
            apply Finset.sum_bij (fun q _ => swap q)
            · intro q hq; exact hR q hq
            · intro a ha b hb hab; exact swap_inj hab
            · intro y hy; refine ⟨swap y, hR y hy, ?_⟩; exact swap_swap y
            · intro q hq; rw [swap_swap q]
      _ = ∑ p ∈ R, c p * (1 - bit m (p i)) := by
            apply Finset.sum_congr rfl
            intro p hp
            rw [show swap p i = !(p i) from rfl, bit_neg]
      _ = ∑ p ∈ R, (c p * 1 - c p * bit m (p i)) := by
            apply Finset.sum_congr rfl
            intro p hp
            rw [mul_sub]
      _ = ∑ p ∈ R, c p * 1 - ∑ p ∈ R, c p * bit m (p i) := by
            rw [Finset.sum_sub_distrib]
      _ = (∑ p ∈ R, c p) - bit m (x i) := by
            rw [hbits i]
            simp
      _ = 1 - bit m (x i) := by rw [hsum]
      _ = bit m ((swap x) i) := by
            rw [show swap x i = !(x i) from rfl, bit_neg]

end PEqualNP.Outside.L_lib_3501

open PEqualNP.Outside.L_lib_3501 in
theorem PEqualNP.Outside.L_lib_3501 : (
∀ (b m : Nat),
  let swap : (Fin b → Bool) → (Fin b → Bool) := fun p i => !p i
  let SwapClosed : Finset (Fin b → Bool) → Prop := fun R => ∀ p ∈ R, swap p ∈ R
  let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
  let InHull : (k : Nat) → Finset (Fin b → Bool) → (Fin b → Bool) → Prop := fun k R x =>
    ∃ c : (Fin b → Bool) → ZMod k,
      (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
  let hull : (k : Nat) → Finset (Fin b → Bool) → Finset (Fin b → Bool) := fun k R =>
    @Finset.filter (Fin b → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
      Finset.univ
  ∀ R : Finset (Fin b → Bool), SwapClosed R → SwapClosed (hull m R)) := by
  intro b m
  change ∀ R : Finset (Fin b → Bool), SwapClosed R → SwapClosed (hull m R)
  intro R hR x hx
  simp only [SwapClosed, hull] at hR hx ⊢
  rw [@Finset.mem_filter (Fin b → Bool) (fun y => InHull m R y) (fun y => Classical.propDecidable (InHull m R y)) Finset.univ x] at hx
  obtain ⟨-, hIn⟩ := hx
  obtain ⟨c, hsum, hbits⟩ := hIn
  rw [@Finset.mem_filter (Fin b → Bool) (fun y => InHull m R y) (fun y => Classical.propDecidable (InHull m R y)) Finset.univ (swap x)]
  refine ⟨Finset.mem_univ _, ?_⟩
  refine ⟨fun q => c (swap q), ?_, ?_⟩
  · rw [sum_swap hR (fun p => c p)]; exact hsum
  · intro i
    calc ∑ q ∈ R, c (swap q) * bit m (q i)
        = ∑ p ∈ R, c p * bit m (swap p i) := by
            apply Finset.sum_bij (fun q _ => swap q)
            · intro q hq; exact hR q hq
            · intro a ha b hb hab; exact swap_inj hab
            · intro y hy; refine ⟨swap y, hR y hy, ?_⟩; exact swap_swap y
            · intro q hq; rw [swap_swap q]
      _ = ∑ p ∈ R, c p * (1 - bit m (p i)) := by
            apply Finset.sum_congr rfl
            intro p hp
            rw [show swap p i = !(p i) from rfl, bit_neg]
      _ = ∑ p ∈ R, (c p * 1 - c p * bit m (p i)) := by
            apply Finset.sum_congr rfl
            intro p hp
            rw [mul_sub]
      _ = ∑ p ∈ R, c p * 1 - ∑ p ∈ R, c p * bit m (p i) := by
            rw [Finset.sum_sub_distrib]
      _ = (∑ p ∈ R, c p) - bit m (x i) := by
            rw [hbits i]
            simp
      _ = 1 - bit m (x i) := by rw [hsum]
      _ = bit m ((swap x) i) := by
            rw [show swap x i = !(x i) from rfl, bit_neg]
