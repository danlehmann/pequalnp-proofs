import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_99198_aux

open PEqualNP.CircuitLowerBounds

def dflt : Gate := ⟨GateOp.or, []⟩

def gates : List Gate :=
  [
   ⟨GateOp.or, [0, 1]⟩,
   ⟨GateOp.or, [26, 3]⟩,
   ⟨GateOp.or, [27, 9]⟩,
   ⟨GateOp.or, [1, 2]⟩,
   ⟨GateOp.or, [29, 4]⟩,
   ⟨GateOp.or, [30, 10]⟩,
   ⟨GateOp.or, [2, 3]⟩,
   ⟨GateOp.or, [32, 5]⟩,
   ⟨GateOp.or, [33, 11]⟩,
   ⟨GateOp.or, [3, 4]⟩,
   ⟨GateOp.or, [35, 6]⟩,
   ⟨GateOp.or, [36, 12]⟩,
   ⟨GateOp.or, [4, 5]⟩,
   ⟨GateOp.or, [38, 7]⟩,
   ⟨GateOp.or, [39, 0]⟩,
   ⟨GateOp.or, [5, 6]⟩,
   ⟨GateOp.or, [41, 8]⟩,
   ⟨GateOp.or, [42, 1]⟩,
   ⟨GateOp.or, [6, 7]⟩,
   ⟨GateOp.or, [44, 9]⟩,
   ⟨GateOp.or, [45, 2]⟩,
   ⟨GateOp.or, [7, 8]⟩,
   ⟨GateOp.or, [47, 10]⟩,
   ⟨GateOp.or, [48, 3]⟩,
   ⟨GateOp.or, [8, 9]⟩,
   ⟨GateOp.or, [50, 11]⟩,
   ⟨GateOp.or, [51, 4]⟩,
   ⟨GateOp.or, [9, 10]⟩,
   ⟨GateOp.or, [53, 12]⟩,
   ⟨GateOp.or, [54, 5]⟩,
   ⟨GateOp.or, [10, 11]⟩,
   ⟨GateOp.or, [56, 0]⟩,
   ⟨GateOp.or, [57, 6]⟩,
   ⟨GateOp.or, [11, 12]⟩,
   ⟨GateOp.or, [59, 1]⟩,
   ⟨GateOp.or, [60, 7]⟩,
   ⟨GateOp.or, [12, 0]⟩,
   ⟨GateOp.or, [62, 2]⟩,
   ⟨GateOp.or, [63, 8]⟩,
   ⟨GateOp.and, [13, 28]⟩,
   ⟨GateOp.and, [14, 31]⟩,
   ⟨GateOp.and, [15, 34]⟩,
   ⟨GateOp.and, [16, 37]⟩,
   ⟨GateOp.and, [17, 40]⟩,
   ⟨GateOp.and, [18, 43]⟩,
   ⟨GateOp.and, [19, 46]⟩,
   ⟨GateOp.and, [20, 49]⟩,
   ⟨GateOp.and, [21, 52]⟩,
   ⟨GateOp.and, [22, 55]⟩,
   ⟨GateOp.and, [23, 58]⟩,
   ⟨GateOp.and, [24, 61]⟩,
   ⟨GateOp.and, [25, 64]⟩,
   ⟨GateOp.and, [13, 28]⟩,
   ⟨GateOp.and, [65, 78]⟩,
   ⟨GateOp.or, [66, 67]⟩,
   ⟨GateOp.or, [80, 68]⟩,
   ⟨GateOp.or, [81, 69]⟩,
   ⟨GateOp.or, [82, 70]⟩,
   ⟨GateOp.or, [83, 71]⟩,
   ⟨GateOp.or, [84, 72]⟩,
   ⟨GateOp.or, [85, 73]⟩,
   ⟨GateOp.or, [86, 74]⟩,
   ⟨GateOp.or, [87, 75]⟩,
   ⟨GateOp.or, [88, 76]⟩,
   ⟨GateOp.or, [89, 77]⟩,
   ⟨GateOp.or, [79, 90]⟩,
  ]

def circ : Circuit := ⟨gates, 91⟩

lemma size_ok : circ.size ≤ 67 := by decide

lemma ao2_ok : PEqualNP.TopForm.IsAO2 26 circ := by decide

lemma nodup_ok : ∀ g ∈ circ.gates, g.inputs.Nodup := by decide

def stp (w : List Bool) (g : Gate) : Bool := g.op.eval (g.inputs.map fun i => w.getD i false)

def val (xs : List Bool) (j : ℕ) : Bool :=
  (gates.foldl (fun w g => w ++ [stp w g]) xs).getD j false

lemma getD_append_single (w : List Bool) (b : Bool) (k : ℕ) (h : k < w.length) :
    (w ++ [b]).getD k false = w.getD k false := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append]
  simp [h]

lemma getD_append_single_right (w : List Bool) (b : Bool) :
    (w ++ [b]).getD w.length false = b := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append]
  simp

lemma fold_prefix (l : List Gate) (init : List Bool) (k : ℕ) (h : k < init.length) :
    (l.foldl (fun w g => w ++ [stp w g]) init).getD k false = init.getD k false := by
  induction l generalizing init k with
  | nil => rfl
  | cons g rest ih =>
      rw [List.foldl_cons]
      have hlen : k < (init ++ [stp init g]).length := by simp [List.length_append]; omega
      rw [ih (init ++ [stp init g]) k hlen]
      rw [getD_append_single init (stp init g) k h]

lemma fold_step (l : List Gate) (init : List Bool) (i : ℕ) (g : Gate) (h : l[i]? = some g) :
    (l.foldl (fun w g => w ++ [stp w g]) init).getD (init.length + i) false
      = stp ((l.take i).foldl (fun w g => w ++ [stp w g]) init) g := by
  induction l generalizing i init with
  | nil => simp at h
  | cons g0 rest ih =>
      rw [List.foldl_cons]
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero] at h
          have hg : g0 = g := Option.some.inj h
          rw [hg]
          simp only [Nat.add_zero]
          have hlen : init.length < (init ++ [stp init g]).length := by simp [List.length_append]
          rw [fold_prefix rest (init ++ [stp init g]) init.length hlen]
          rw [getD_append_single_right init (stp init g)]
          rfl
      | succ j =>
          have h' : rest[j]? = some g := by simpa using h
          have hidx : init.length + (j + 1) = (init ++ [stp init g0]).length + j := by
            simp [List.length_append]
            omega
          rw [hidx]
          rw [ih (init ++ [stp init g0]) j h']
          have hgoal :
              List.foldl (fun w g => w ++ [stp w g]) (init ++ [stp init g0]) (List.take j rest)
                = List.foldl (fun w g => w ++ [stp w g]) init (List.take (j + 1) (g0 :: rest)) := by
            rw [List.take_succ_cons, List.foldl_cons]
          rw [hgoal]

lemma fold_len (l : List Gate) (init : List Bool) :
    (l.foldl (fun w g => w ++ [stp w g]) init).length = init.length + l.length := by
  induction l generalizing init with
  | nil => simp
  | cons g rest ih =>
      rw [List.foldl_cons]
      rw [ih (init ++ [stp init g])]
      simp [List.length_append]
      omega

lemma take_drop_fold (l : List Gate) (init : List Bool) (i : ℕ) :
    l.foldl (fun w g => w ++ [stp w g]) init
      = (l.drop i).foldl (fun w g => w ++ [stp w g])
          ((l.take i).foldl (fun w g => w ++ [stp w g]) init) := by
  conv_lhs => rw [← List.take_append_drop i l]
  rw [List.foldl_append]

lemma getElem?_getD_self (i : ℕ) (hi : i < gates.length) :
    gates[i]? = some (gates.getD i dflt) := by
  have hne : gates[i]? ≠ none := by
    intro h
    have := List.getElem?_eq_none_iff.mp h
    omega
  cases h : gates[i]? with
  | none => exact absurd h hne
  | some g => rw [List.getD_eq_getElem?_getD, h]; rfl

lemma prefix_val (xs : List Bool) (i j : ℕ) (hi : i ≤ gates.length) (hj : j < xs.length + i) :
    ((gates.take i).foldl (fun w g => w ++ [stp w g]) xs).getD j false = val xs j := by
  have h1 : gates.foldl (fun w g => w ++ [stp w g]) xs
      = (gates.drop i).foldl (fun w g => w ++ [stp w g])
          ((gates.take i).foldl (fun w g => w ++ [stp w g]) xs) := take_drop_fold gates xs i
  have hlen : j < ((gates.take i).foldl (fun w g => w ++ [stp w g]) xs).length := by
    rw [fold_len (gates.take i) xs, List.length_take_of_le hi]
    exact hj
  unfold val
  rw [h1]
  exact (fold_prefix (gates.drop i) ((gates.take i).foldl (fun w g => w ++ [stp w g]) xs) j hlen).symm

lemma gate_step (xs : List Bool) (hx : xs.length = 26) (i : ℕ) (hi : i < 66) :
    val xs (26 + i) = (gates.getD i dflt).op.eval ((gates.getD i dflt).inputs.map fun j =>
        ((gates.take i).foldl (fun w g => w ++ [stp w g]) xs).getD j false) := by
  have hgl : gates.length = 66 := by decide
  have hi' : i < gates.length := by rw [hgl]; exact hi
  have h : gates[i]? = some (gates.getD i dflt) := getElem?_getD_self i hi'
  have hs := fold_step gates xs i (gates.getD i dflt) h
  rw [show val xs (26 + i)
      = (gates.foldl (fun w g => w ++ [stp w g]) xs).getD (xs.length + i) false from by
        unfold val
        rw [hx]]
  rw [hs]
  rfl

lemma input_val (xs : List Bool) (j : ℕ) (hj : j < xs.length) :
    val xs j = xs.getD j false := by
  unfold val
  exact fold_prefix gates xs j hj

lemma ofFn_getD (f : Fin 26 → Bool) (i : Fin 26) :
    (List.ofFn f).getD i.val false = f i := by
  rw [List.getD_eq_getElem _ _ (by simpa using i.isLt), List.getElem_ofFn (by simpa using i.isLt)]

lemma eval_or (a b : Bool) : GateOp.or.eval [a, b] = (a || b) := by
  cases a <;> cases b <;> rfl

lemma eval_and (a b : Bool) : GateOp.and.eval [a, b] = (a && b) := by
  cases a <;> cases b <;> rfl

lemma stp_or (w : List Bool) (a b : ℕ) :
    stp w ⟨GateOp.or, [a, b]⟩ = (w.getD a false || w.getD b false) := by
  change GateOp.or.eval [w.getD a false, w.getD b false] = (w.getD a false || w.getD b false)
  rw [eval_or]

lemma stp_and (w : List Bool) (a b : ℕ) :
    stp w ⟨GateOp.and, [a, b]⟩ = (w.getD a false && w.getD b false) := by
  change GateOp.and.eval [w.getD a false, w.getD b false] = (w.getD a false && w.getD b false)
  rw [eval_and]

lemma nand_self (p : Bool) : (!p && p) = false := by
  cases p <;> rfl

lemma or4bool (a b c d : Bool) : (((a || b) || c) || d) = (a || (b || (c || d))) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

lemma gd0 : gates.getD 0 dflt = ⟨GateOp.or, [0, 1]⟩ := rfl
lemma gd1 : gates.getD 1 dflt = ⟨GateOp.or, [26, 3]⟩ := rfl
lemma gd2 : gates.getD 2 dflt = ⟨GateOp.or, [27, 9]⟩ := rfl
lemma gd3 : gates.getD 3 dflt = ⟨GateOp.or, [1, 2]⟩ := rfl
lemma gd4 : gates.getD 4 dflt = ⟨GateOp.or, [29, 4]⟩ := rfl
lemma gd5 : gates.getD 5 dflt = ⟨GateOp.or, [30, 10]⟩ := rfl
lemma gd6 : gates.getD 6 dflt = ⟨GateOp.or, [2, 3]⟩ := rfl
lemma gd7 : gates.getD 7 dflt = ⟨GateOp.or, [32, 5]⟩ := rfl
lemma gd8 : gates.getD 8 dflt = ⟨GateOp.or, [33, 11]⟩ := rfl
lemma gd9 : gates.getD 9 dflt = ⟨GateOp.or, [3, 4]⟩ := rfl
lemma gd10 : gates.getD 10 dflt = ⟨GateOp.or, [35, 6]⟩ := rfl
lemma gd11 : gates.getD 11 dflt = ⟨GateOp.or, [36, 12]⟩ := rfl
lemma gd12 : gates.getD 12 dflt = ⟨GateOp.or, [4, 5]⟩ := rfl
lemma gd13 : gates.getD 13 dflt = ⟨GateOp.or, [38, 7]⟩ := rfl
lemma gd14 : gates.getD 14 dflt = ⟨GateOp.or, [39, 0]⟩ := rfl
lemma gd15 : gates.getD 15 dflt = ⟨GateOp.or, [5, 6]⟩ := rfl
lemma gd16 : gates.getD 16 dflt = ⟨GateOp.or, [41, 8]⟩ := rfl
lemma gd17 : gates.getD 17 dflt = ⟨GateOp.or, [42, 1]⟩ := rfl
lemma gd18 : gates.getD 18 dflt = ⟨GateOp.or, [6, 7]⟩ := rfl
lemma gd19 : gates.getD 19 dflt = ⟨GateOp.or, [44, 9]⟩ := rfl
lemma gd20 : gates.getD 20 dflt = ⟨GateOp.or, [45, 2]⟩ := rfl
lemma gd21 : gates.getD 21 dflt = ⟨GateOp.or, [7, 8]⟩ := rfl
lemma gd22 : gates.getD 22 dflt = ⟨GateOp.or, [47, 10]⟩ := rfl
lemma gd23 : gates.getD 23 dflt = ⟨GateOp.or, [48, 3]⟩ := rfl
lemma gd24 : gates.getD 24 dflt = ⟨GateOp.or, [8, 9]⟩ := rfl
lemma gd25 : gates.getD 25 dflt = ⟨GateOp.or, [50, 11]⟩ := rfl
lemma gd26 : gates.getD 26 dflt = ⟨GateOp.or, [51, 4]⟩ := rfl
lemma gd27 : gates.getD 27 dflt = ⟨GateOp.or, [9, 10]⟩ := rfl
lemma gd28 : gates.getD 28 dflt = ⟨GateOp.or, [53, 12]⟩ := rfl
lemma gd29 : gates.getD 29 dflt = ⟨GateOp.or, [54, 5]⟩ := rfl
lemma gd30 : gates.getD 30 dflt = ⟨GateOp.or, [10, 11]⟩ := rfl
lemma gd31 : gates.getD 31 dflt = ⟨GateOp.or, [56, 0]⟩ := rfl
lemma gd32 : gates.getD 32 dflt = ⟨GateOp.or, [57, 6]⟩ := rfl
lemma gd33 : gates.getD 33 dflt = ⟨GateOp.or, [11, 12]⟩ := rfl
lemma gd34 : gates.getD 34 dflt = ⟨GateOp.or, [59, 1]⟩ := rfl
lemma gd35 : gates.getD 35 dflt = ⟨GateOp.or, [60, 7]⟩ := rfl
lemma gd36 : gates.getD 36 dflt = ⟨GateOp.or, [12, 0]⟩ := rfl
lemma gd37 : gates.getD 37 dflt = ⟨GateOp.or, [62, 2]⟩ := rfl
lemma gd38 : gates.getD 38 dflt = ⟨GateOp.or, [63, 8]⟩ := rfl
lemma gd39 : gates.getD 39 dflt = ⟨GateOp.and, [13, 28]⟩ := rfl
lemma gd40 : gates.getD 40 dflt = ⟨GateOp.and, [14, 31]⟩ := rfl
lemma gd41 : gates.getD 41 dflt = ⟨GateOp.and, [15, 34]⟩ := rfl
lemma gd42 : gates.getD 42 dflt = ⟨GateOp.and, [16, 37]⟩ := rfl
lemma gd43 : gates.getD 43 dflt = ⟨GateOp.and, [17, 40]⟩ := rfl
lemma gd44 : gates.getD 44 dflt = ⟨GateOp.and, [18, 43]⟩ := rfl
lemma gd45 : gates.getD 45 dflt = ⟨GateOp.and, [19, 46]⟩ := rfl
lemma gd46 : gates.getD 46 dflt = ⟨GateOp.and, [20, 49]⟩ := rfl
lemma gd47 : gates.getD 47 dflt = ⟨GateOp.and, [21, 52]⟩ := rfl
lemma gd48 : gates.getD 48 dflt = ⟨GateOp.and, [22, 55]⟩ := rfl
lemma gd49 : gates.getD 49 dflt = ⟨GateOp.and, [23, 58]⟩ := rfl
lemma gd50 : gates.getD 50 dflt = ⟨GateOp.and, [24, 61]⟩ := rfl
lemma gd51 : gates.getD 51 dflt = ⟨GateOp.and, [25, 64]⟩ := rfl
lemma gd52 : gates.getD 52 dflt = ⟨GateOp.and, [13, 28]⟩ := rfl
lemma gd53 : gates.getD 53 dflt = ⟨GateOp.and, [65, 78]⟩ := rfl
lemma gd54 : gates.getD 54 dflt = ⟨GateOp.or, [66, 67]⟩ := rfl
lemma gd55 : gates.getD 55 dflt = ⟨GateOp.or, [80, 68]⟩ := rfl
lemma gd56 : gates.getD 56 dflt = ⟨GateOp.or, [81, 69]⟩ := rfl
lemma gd57 : gates.getD 57 dflt = ⟨GateOp.or, [82, 70]⟩ := rfl
lemma gd58 : gates.getD 58 dflt = ⟨GateOp.or, [83, 71]⟩ := rfl
lemma gd59 : gates.getD 59 dflt = ⟨GateOp.or, [84, 72]⟩ := rfl
lemma gd60 : gates.getD 60 dflt = ⟨GateOp.or, [85, 73]⟩ := rfl
lemma gd61 : gates.getD 61 dflt = ⟨GateOp.or, [86, 74]⟩ := rfl
lemma gd62 : gates.getD 62 dflt = ⟨GateOp.or, [87, 75]⟩ := rfl
lemma gd63 : gates.getD 63 dflt = ⟨GateOp.or, [88, 76]⟩ := rfl
lemma gd64 : gates.getD 64 dflt = ⟨GateOp.or, [89, 77]⟩ := rfl
lemma gd65 : gates.getD 65 dflt = ⟨GateOp.or, [79, 90]⟩ := rfl

lemma vg0 (xs : List Bool) (hx : xs.length = 26) : val xs 26 = (val xs 0 || val xs 1) := by
  have h : val xs (26 + 0) = stp ((gates.take 0).foldl (fun w g => w ++ [stp w g]) xs) (gates.getD 0 dflt) := gate_step xs hx 0 (by decide)
  rw [show (26 + 0 : ℕ) = 26 from rfl] at h
  rw [h, gd0, stp_or]
  rw [prefix_val xs 0 0 (by decide) (by omega), prefix_val xs 0 1 (by decide) (by omega)]

lemma vg1 (xs : List Bool) (hx : xs.length = 26) : val xs 27 = (val xs 26 || val xs 3) := by
  have h : val xs (26 + 1) = stp ((gates.take 1).foldl (fun w g => w ++ [stp w g]) xs) (gates.getD 1 dflt) := gate_step xs hx 1 (by decide)
  rw [show (26 + 1 : ℕ) = 27 from rfl] at h
  rw [h, gd1, stp_or]
  rw [prefix_val xs 1 26 (by decide) (by omega), prefix_val xs 1 3 (by decide) (by omega)]

lemma vg2 (xs : List Bool) (hx : xs.length = 26) : val xs 28 = (val xs 27 || val xs 9) := by
  have h : val xs (26 + 2) = stp ((gates.take 2).foldl (fun w g => w ++ [stp w g]) xs) (gates.getD 2 dflt) := gate_step xs hx 2 (by decide)
  rw [show (26 + 2 : ℕ) = 28 from rfl] at h
  rw [h, gd2, stp_or]
  rw [prefix_val xs 2 27 (by decide) (by omega), prefix_val xs 2 9 (by decide) (by omega)]

lemma vg3 (xs : List Bool) (hx : xs.length = 26) : val xs 29 = (val xs 1 || val xs 2) := by
  have h : val xs (26 + 3) = stp ((gates.take 3).foldl (fun w g => w ++ [stp w g]) xs) (gates.getD 3 dflt) := gate_step xs hx 3 (by decide)
  rw [show (26 + 3 : ℕ) = 29 from rfl] at h
  rw [h, gd3, stp_or]
  rw [prefix_val xs 3 1 (by decide) (by omega), prefix_val xs 3 2 (by decide) (by omega)]

lemma vg4 (xs : List Bool) (hx : xs.length = 26) : val xs 30 = (val xs 29 || val xs 4) := by
  have h : val xs (26 + 4) = stp ((gates.take 4).foldl (fun w g => w ++ [stp w g]) xs) (gates.getD 4 dflt) := gate_step xs hx 4 (by decide)
  rw [show (26 + 4 : ℕ) = 30 from rfl] at h
  rw [h, gd4, stp_or]
  rw [prefix_val xs 4 29 (by decide) (by omega), prefix_val xs 4 4 (by decide) (by omega)]

lemma vg5 (xs : List Bool) (hx : xs.length = 26) : val xs 31 = (val xs 30 || val xs 10) := by
  have h : val xs (26 + 5) = stp ((gates.take 5).foldl (fun w g => w ++ [stp w g]) xs) (gates.getD 5 dflt) := gate_step xs hx 5 (by decide)
  rw [show (26 + 5 : ℕ) = 31 from rfl] at h
  rw [h, gd5, stp_or]
  rw [prefix_val xs 5 30 (by decide) (by omega), prefix_val xs 5 10 (by decide) (by omega)]

lemma vg6 (xs : List Bool) (hx : xs.length = 26) : val xs 32 = (val xs 2 || val xs 3) := by
  have h : val xs (26 + 6) = stp ((gates.take 6).foldl (fun w g => w ++ [stp w g]) xs) (gates.getD 6 dflt) := gate_step xs hx 6 (by decide)
  rw [show (26 + 6 : ℕ) = 32 from rfl] at h
  rw [h, gd6, stp_or]
  rw [prefix_val xs 6 2 (by decide) (by omega), prefix_val xs 6 3 (by decide) (by omega)]

lemma vg7 (xs : List Bool) (hx : xs.length = 26) : val xs 33 = (val xs 32 || val xs 5) := by
  have h : val xs (26 + 7) = stp ((gates.take 7).foldl (fun w g => w ++ [stp w g]) xs) (gates.getD 7 dflt) := gate_step xs hx 7 (by decide)
  rw [show (26 + 7 : ℕ) = 33 from rfl] at h
  rw [h, gd7, stp_or]
  rw [prefix_val xs 7 32 (by decide) (by omega), prefix_val xs 7 5 (by decide) (by omega)]

lemma vg8 (xs : List Bool) (hx : xs.length = 26) : val xs 34 = (val xs 33 || val xs 11) := by
  have h : val xs (26 + 8) = stp ((gates.take 8).foldl (fun w g => w ++ [stp w g]) xs) (gates.getD 8 dflt) := gate_step xs hx 8 (by decide)
  rw [show (26 + 8 : ℕ) = 34 from rfl] at h
  rw [h, gd8, stp_or]
  rw [prefix_val xs 8 33 (by decide) (by omega), prefix_val xs 8 11 (by decide) (by omega)]

lemma vg9 (xs : List Bool) (hx : xs.length = 26) : val xs 35 = (val xs 3 || val xs 4) := by
  have h : val xs (26 + 9) = stp ((gates.take 9).foldl (fun w g => w ++ [stp w g]) xs) (gates.getD 9 dflt) := gate_step xs hx 9 (by decide)
  rw [show (26 + 9 : ℕ) = 35 from rfl] at h
  rw [h, gd9, stp_or]
  rw [prefix_val xs 9 3 (by decide) (by omega), prefix_val xs 9 4 (by decide) (by omega)]

lemma vg10 (xs : List Bool) (hx : xs.length = 26) : val xs 36 = (val xs 35 || val xs 6) := by
  have h : val xs (26 + 10) = stp ((gates.take 10).foldl (fun w g => w ++ [stp w g]) xs) (gates.getD 10 dflt) := gate_step xs hx 10 (by decide)
  rw [show (26 + 10 : ℕ) = 36 from rfl] at h
  rw [h, gd10, stp_or]
  rw [prefix_val xs 10 35 (by decide) (by omega), prefix_val xs 10 6 (by decide) (by omega)]

lemma vg11 (xs : List Bool) (hx : xs.length = 26) : val xs 37 = (val xs 36 || val xs 12) := by
  have h : val xs (26 + 11) = stp ((gates.take 11).foldl (fun w g => w ++ [stp w g]) xs) (gates.getD 11 dflt) := gate_step xs hx 11 (by decide)
  rw [show (26 + 11 : ℕ) = 37 from rfl] at h
  rw [h, gd11, stp_or]
  rw [prefix_val xs 11 36 (by decide) (by omega), prefix_val xs 11 12 (by decide) (by omega)]

lemma vg12 (xs : List Bool) (hx : xs.length = 26) : val xs 38 = (val xs 4 || val xs 5) := by
  have h : val xs (26 + 12) = stp ((gates.take 12).foldl (fun w g => w ++ [stp w g]) xs) (gates.getD 12 dflt) := gate_step xs hx 12 (by decide)
  rw [show (26 + 12 : ℕ) = 38 from rfl] at h
  rw [h, gd12, stp_or]
  rw [prefix_val xs 12 4 (by decide) (by omega), prefix_val xs 12 5 (by decide) (by omega)]

lemma vg13 (xs : List Bool) (hx : xs.length = 26) : val xs 39 = (val xs 38 || val xs 7) := by
  have h : val xs (26 + 13) = stp ((gates.take 13).foldl (fun w g => w ++ [stp w g]) xs) (gates.getD 13 dflt) := gate_step xs hx 13 (by decide)
  rw [show (26 + 13 : ℕ) = 39 from rfl] at h
  rw [h, gd13, stp_or]
  rw [prefix_val xs 13 38 (by decide) (by omega), prefix_val xs 13 7 (by decide) (by omega)]

lemma vg14 (xs : List Bool) (hx : xs.length = 26) : val xs 40 = (val xs 39 || val xs 0) := by
  have h : val xs (26 + 14) = stp ((gates.take 14).foldl (fun w g => w ++ [stp w g]) xs) (gates.getD 14 dflt) := gate_step xs hx 14 (by decide)
  rw [show (26 + 14 : ℕ) = 40 from rfl] at h
  rw [h, gd14, stp_or]
  rw [prefix_val xs 14 39 (by decide) (by omega), prefix_val xs 14 0 (by decide) (by omega)]

lemma vg15 (xs : List Bool) (hx : xs.length = 26) : val xs 41 = (val xs 5 || val xs 6) := by
  have h : val xs (26 + 15) = stp ((gates.take 15).foldl (fun w g => w ++ [stp w g]) xs) (gates.getD 15 dflt) := gate_step xs hx 15 (by decide)
  rw [show (26 + 15 : ℕ) = 41 from rfl] at h
  rw [h, gd15, stp_or]
  rw [prefix_val xs 15 5 (by decide) (by omega), prefix_val xs 15 6 (by decide) (by omega)]

lemma vg16 (xs : List Bool) (hx : xs.length = 26) : val xs 42 = (val xs 41 || val xs 8) := by
  have h : val xs (26 + 16) = stp ((gates.take 16).foldl (fun w g => w ++ [stp w g]) xs) (gates.getD 16 dflt) := gate_step xs hx 16 (by decide)
  rw [show (26 + 16 : ℕ) = 42 from rfl] at h
  rw [h, gd16, stp_or]
  rw [prefix_val xs 16 41 (by decide) (by omega), prefix_val xs 16 8 (by decide) (by omega)]

lemma vg17 (xs : List Bool) (hx : xs.length = 26) : val xs 43 = (val xs 42 || val xs 1) := by
  have h : val xs (26 + 17) = stp ((gates.take 17).foldl (fun w g => w ++ [stp w g]) xs) (gates.getD 17 dflt) := gate_step xs hx 17 (by decide)
  rw [show (26 + 17 : ℕ) = 43 from rfl] at h
  rw [h, gd17, stp_or]
  rw [prefix_val xs 17 42 (by decide) (by omega), prefix_val xs 17 1 (by decide) (by omega)]

lemma vg18 (xs : List Bool) (hx : xs.length = 26) : val xs 44 = (val xs 6 || val xs 7) := by
  have h : val xs (26 + 18) = stp ((gates.take 18).foldl (fun w g => w ++ [stp w g]) xs) (gates.getD 18 dflt) := gate_step xs hx 18 (by decide)
  rw [show (26 + 18 : ℕ) = 44 from rfl] at h
  rw [h, gd18, stp_or]
  rw [prefix_val xs 18 6 (by decide) (by omega), prefix_val xs 18 7 (by decide) (by omega)]

lemma vg19 (xs : List Bool) (hx : xs.length = 26) : val xs 45 = (val xs 44 || val xs 9) := by
  have h : val xs (26 + 19) = stp ((gates.take 19).foldl (fun w g => w ++ [stp w g]) xs) (gates.getD 19 dflt) := gate_step xs hx 19 (by decide)
  rw [show (26 + 19 : ℕ) = 45 from rfl] at h
  rw [h, gd19, stp_or]
  rw [prefix_val xs 19 44 (by decide) (by omega), prefix_val xs 19 9 (by decide) (by omega)]

lemma vg20 (xs : List Bool) (hx : xs.length = 26) : val xs 46 = (val xs 45 || val xs 2) := by
  have h : val xs (26 + 20) = stp ((gates.take 20).foldl (fun w g => w ++ [stp w g]) xs) (gates.getD 20 dflt) := gate_step xs hx 20 (by decide)
  rw [show (26 + 20 : ℕ) = 46 from rfl] at h
  rw [h, gd20, stp_or]
  rw [prefix_val xs 20 45 (by decide) (by omega), prefix_val xs 20 2 (by decide) (by omega)]

lemma vg21 (xs : List Bool) (hx : xs.length = 26) : val xs 47 = (val xs 7 || val xs 8) := by
  have h : val xs (26 + 21) = stp ((gates.take 21).foldl (fun w g => w ++ [stp w g]) xs) (gates.getD 21 dflt) := gate_step xs hx 21 (by decide)
  rw [show (26 + 21 : ℕ) = 47 from rfl] at h
  rw [h, gd21, stp_or]
  rw [prefix_val xs 21 7 (by decide) (by omega), prefix_val xs 21 8 (by decide) (by omega)]

lemma vg22 (xs : List Bool) (hx : xs.length = 26) : val xs 48 = (val xs 47 || val xs 10) := by
  have h : val xs (26 + 22) = stp ((gates.take 22).foldl (fun w g => w ++ [stp w g]) xs) (gates.getD 22 dflt) := gate_step xs hx 22 (by decide)
  rw [show (26 + 22 : ℕ) = 48 from rfl] at h
  rw [h, gd22, stp_or]
  rw [prefix_val xs 22 47 (by decide) (by omega), prefix_val xs 22 10 (by decide) (by omega)]

lemma vg23 (xs : List Bool) (hx : xs.length = 26) : val xs 49 = (val xs 48 || val xs 3) := by
  have h : val xs (26 + 23) = stp ((gates.take 23).foldl (fun w g => w ++ [stp w g]) xs) (gates.getD 23 dflt) := gate_step xs hx 23 (by decide)
  rw [show (26 + 23 : ℕ) = 49 from rfl] at h
  rw [h, gd23, stp_or]
  rw [prefix_val xs 23 48 (by decide) (by omega), prefix_val xs 23 3 (by decide) (by omega)]

lemma vg24 (xs : List Bool) (hx : xs.length = 26) : val xs 50 = (val xs 8 || val xs 9) := by
  have h : val xs (26 + 24) = stp ((gates.take 24).foldl (fun w g => w ++ [stp w g]) xs) (gates.getD 24 dflt) := gate_step xs hx 24 (by decide)
  rw [show (26 + 24 : ℕ) = 50 from rfl] at h
  rw [h, gd24, stp_or]
  rw [prefix_val xs 24 8 (by decide) (by omega), prefix_val xs 24 9 (by decide) (by omega)]

lemma vg25 (xs : List Bool) (hx : xs.length = 26) : val xs 51 = (val xs 50 || val xs 11) := by
  have h : val xs (26 + 25) = stp ((gates.take 25).foldl (fun w g => w ++ [stp w g]) xs) (gates.getD 25 dflt) := gate_step xs hx 25 (by decide)
  rw [show (26 + 25 : ℕ) = 51 from rfl] at h
  rw [h, gd25, stp_or]
  rw [prefix_val xs 25 50 (by decide) (by omega), prefix_val xs 25 11 (by decide) (by omega)]

lemma vg26 (xs : List Bool) (hx : xs.length = 26) : val xs 52 = (val xs 51 || val xs 4) := by
  have h : val xs (26 + 26) = stp ((gates.take 26).foldl (fun w g => w ++ [stp w g]) xs) (gates.getD 26 dflt) := gate_step xs hx 26 (by decide)
  rw [show (26 + 26 : ℕ) = 52 from rfl] at h
  rw [h, gd26, stp_or]
  rw [prefix_val xs 26 51 (by decide) (by omega), prefix_val xs 26 4 (by decide) (by omega)]

lemma vg27 (xs : List Bool) (hx : xs.length = 26) : val xs 53 = (val xs 9 || val xs 10) := by
  have h : val xs (26 + 27) = stp ((gates.take 27).foldl (fun w g => w ++ [stp w g]) xs) (gates.getD 27 dflt) := gate_step xs hx 27 (by decide)
  rw [show (26 + 27 : ℕ) = 53 from rfl] at h
  rw [h, gd27, stp_or]
  rw [prefix_val xs 27 9 (by decide) (by omega), prefix_val xs 27 10 (by decide) (by omega)]

lemma vg28 (xs : List Bool) (hx : xs.length = 26) : val xs 54 = (val xs 53 || val xs 12) := by
  have h : val xs (26 + 28) = stp ((gates.take 28).foldl (fun w g => w ++ [stp w g]) xs) (gates.getD 28 dflt) := gate_step xs hx 28 (by decide)
  rw [show (26 + 28 : ℕ) = 54 from rfl] at h
  rw [h, gd28, stp_or]
  rw [prefix_val xs 28 53 (by decide) (by omega), prefix_val xs 28 12 (by decide) (by omega)]

lemma vg29 (xs : List Bool) (hx : xs.length = 26) : val xs 55 = (val xs 54 || val xs 5) := by
  have h : val xs (26 + 29) = stp ((gates.take 29).foldl (fun w g => w ++ [stp w g]) xs) (gates.getD 29 dflt) := gate_step xs hx 29 (by decide)
  rw [show (26 + 29 : ℕ) = 55 from rfl] at h
  rw [h, gd29, stp_or]
  rw [prefix_val xs 29 54 (by decide) (by omega), prefix_val xs 29 5 (by decide) (by omega)]

lemma vg30 (xs : List Bool) (hx : xs.length = 26) : val xs 56 = (val xs 10 || val xs 11) := by
  have h : val xs (26 + 30) = stp ((gates.take 30).foldl (fun w g => w ++ [stp w g]) xs) (gates.getD 30 dflt) := gate_step xs hx 30 (by decide)
  rw [show (26 + 30 : ℕ) = 56 from rfl] at h
  rw [h, gd30, stp_or]
  rw [prefix_val xs 30 10 (by decide) (by omega), prefix_val xs 30 11 (by decide) (by omega)]

lemma vg31 (xs : List Bool) (hx : xs.length = 26) : val xs 57 = (val xs 56 || val xs 0) := by
  have h : val xs (26 + 31) = stp ((gates.take 31).foldl (fun w g => w ++ [stp w g]) xs) (gates.getD 31 dflt) := gate_step xs hx 31 (by decide)
  rw [show (26 + 31 : ℕ) = 57 from rfl] at h
  rw [h, gd31, stp_or]
  rw [prefix_val xs 31 56 (by decide) (by omega), prefix_val xs 31 0 (by decide) (by omega)]

lemma vg32 (xs : List Bool) (hx : xs.length = 26) : val xs 58 = (val xs 57 || val xs 6) := by
  have h : val xs (26 + 32) = stp ((gates.take 32).foldl (fun w g => w ++ [stp w g]) xs) (gates.getD 32 dflt) := gate_step xs hx 32 (by decide)
  rw [show (26 + 32 : ℕ) = 58 from rfl] at h
  rw [h, gd32, stp_or]
  rw [prefix_val xs 32 57 (by decide) (by omega), prefix_val xs 32 6 (by decide) (by omega)]

lemma vg33 (xs : List Bool) (hx : xs.length = 26) : val xs 59 = (val xs 11 || val xs 12) := by
  have h : val xs (26 + 33) = stp ((gates.take 33).foldl (fun w g => w ++ [stp w g]) xs) (gates.getD 33 dflt) := gate_step xs hx 33 (by decide)
  rw [show (26 + 33 : ℕ) = 59 from rfl] at h
  rw [h, gd33, stp_or]
  rw [prefix_val xs 33 11 (by decide) (by omega), prefix_val xs 33 12 (by decide) (by omega)]

lemma vg34 (xs : List Bool) (hx : xs.length = 26) : val xs 60 = (val xs 59 || val xs 1) := by
  have h : val xs (26 + 34) = stp ((gates.take 34).foldl (fun w g => w ++ [stp w g]) xs) (gates.getD 34 dflt) := gate_step xs hx 34 (by decide)
  rw [show (26 + 34 : ℕ) = 60 from rfl] at h
  rw [h, gd34, stp_or]
  rw [prefix_val xs 34 59 (by decide) (by omega), prefix_val xs 34 1 (by decide) (by omega)]

lemma vg35 (xs : List Bool) (hx : xs.length = 26) : val xs 61 = (val xs 60 || val xs 7) := by
  have h : val xs (26 + 35) = stp ((gates.take 35).foldl (fun w g => w ++ [stp w g]) xs) (gates.getD 35 dflt) := gate_step xs hx 35 (by decide)
  rw [show (26 + 35 : ℕ) = 61 from rfl] at h
  rw [h, gd35, stp_or]
  rw [prefix_val xs 35 60 (by decide) (by omega), prefix_val xs 35 7 (by decide) (by omega)]

lemma vg36 (xs : List Bool) (hx : xs.length = 26) : val xs 62 = (val xs 12 || val xs 0) := by
  have h : val xs (26 + 36) = stp ((gates.take 36).foldl (fun w g => w ++ [stp w g]) xs) (gates.getD 36 dflt) := gate_step xs hx 36 (by decide)
  rw [show (26 + 36 : ℕ) = 62 from rfl] at h
  rw [h, gd36, stp_or]
  rw [prefix_val xs 36 12 (by decide) (by omega), prefix_val xs 36 0 (by decide) (by omega)]

lemma vg37 (xs : List Bool) (hx : xs.length = 26) : val xs 63 = (val xs 62 || val xs 2) := by
  have h : val xs (26 + 37) = stp ((gates.take 37).foldl (fun w g => w ++ [stp w g]) xs) (gates.getD 37 dflt) := gate_step xs hx 37 (by decide)
  rw [show (26 + 37 : ℕ) = 63 from rfl] at h
  rw [h, gd37, stp_or]
  rw [prefix_val xs 37 62 (by decide) (by omega), prefix_val xs 37 2 (by decide) (by omega)]

lemma vg38 (xs : List Bool) (hx : xs.length = 26) : val xs 64 = (val xs 63 || val xs 8) := by
  have h : val xs (26 + 38) = stp ((gates.take 38).foldl (fun w g => w ++ [stp w g]) xs) (gates.getD 38 dflt) := gate_step xs hx 38 (by decide)
  rw [show (26 + 38 : ℕ) = 64 from rfl] at h
  rw [h, gd38, stp_or]
  rw [prefix_val xs 38 63 (by decide) (by omega), prefix_val xs 38 8 (by decide) (by omega)]

lemma vg39 (xs : List Bool) (hx : xs.length = 26) : val xs 65 = (val xs 13 && val xs 28) := by
  have h : val xs (26 + 39) = stp ((gates.take 39).foldl (fun w g => w ++ [stp w g]) xs) (gates.getD 39 dflt) := gate_step xs hx 39 (by decide)
  rw [show (26 + 39 : ℕ) = 65 from rfl] at h
  rw [h, gd39, stp_and]
  rw [prefix_val xs 39 13 (by decide) (by omega), prefix_val xs 39 28 (by decide) (by omega)]

lemma vg40 (xs : List Bool) (hx : xs.length = 26) : val xs 66 = (val xs 14 && val xs 31) := by
  have h : val xs (26 + 40) = stp ((gates.take 40).foldl (fun w g => w ++ [stp w g]) xs) (gates.getD 40 dflt) := gate_step xs hx 40 (by decide)
  rw [show (26 + 40 : ℕ) = 66 from rfl] at h
  rw [h, gd40, stp_and]
  rw [prefix_val xs 40 14 (by decide) (by omega), prefix_val xs 40 31 (by decide) (by omega)]

lemma vg41 (xs : List Bool) (hx : xs.length = 26) : val xs 67 = (val xs 15 && val xs 34) := by
  have h : val xs (26 + 41) = stp ((gates.take 41).foldl (fun w g => w ++ [stp w g]) xs) (gates.getD 41 dflt) := gate_step xs hx 41 (by decide)
  rw [show (26 + 41 : ℕ) = 67 from rfl] at h
  rw [h, gd41, stp_and]
  rw [prefix_val xs 41 15 (by decide) (by omega), prefix_val xs 41 34 (by decide) (by omega)]

lemma vg42 (xs : List Bool) (hx : xs.length = 26) : val xs 68 = (val xs 16 && val xs 37) := by
  have h : val xs (26 + 42) = stp ((gates.take 42).foldl (fun w g => w ++ [stp w g]) xs) (gates.getD 42 dflt) := gate_step xs hx 42 (by decide)
  rw [show (26 + 42 : ℕ) = 68 from rfl] at h
  rw [h, gd42, stp_and]
  rw [prefix_val xs 42 16 (by decide) (by omega), prefix_val xs 42 37 (by decide) (by omega)]

lemma vg43 (xs : List Bool) (hx : xs.length = 26) : val xs 69 = (val xs 17 && val xs 40) := by
  have h : val xs (26 + 43) = stp ((gates.take 43).foldl (fun w g => w ++ [stp w g]) xs) (gates.getD 43 dflt) := gate_step xs hx 43 (by decide)
  rw [show (26 + 43 : ℕ) = 69 from rfl] at h
  rw [h, gd43, stp_and]
  rw [prefix_val xs 43 17 (by decide) (by omega), prefix_val xs 43 40 (by decide) (by omega)]

lemma vg44 (xs : List Bool) (hx : xs.length = 26) : val xs 70 = (val xs 18 && val xs 43) := by
  have h : val xs (26 + 44) = stp ((gates.take 44).foldl (fun w g => w ++ [stp w g]) xs) (gates.getD 44 dflt) := gate_step xs hx 44 (by decide)
  rw [show (26 + 44 : ℕ) = 70 from rfl] at h
  rw [h, gd44, stp_and]
  rw [prefix_val xs 44 18 (by decide) (by omega), prefix_val xs 44 43 (by decide) (by omega)]

lemma vg45 (xs : List Bool) (hx : xs.length = 26) : val xs 71 = (val xs 19 && val xs 46) := by
  have h : val xs (26 + 45) = stp ((gates.take 45).foldl (fun w g => w ++ [stp w g]) xs) (gates.getD 45 dflt) := gate_step xs hx 45 (by decide)
  rw [show (26 + 45 : ℕ) = 71 from rfl] at h
  rw [h, gd45, stp_and]
  rw [prefix_val xs 45 19 (by decide) (by omega), prefix_val xs 45 46 (by decide) (by omega)]

lemma vg46 (xs : List Bool) (hx : xs.length = 26) : val xs 72 = (val xs 20 && val xs 49) := by
  have h : val xs (26 + 46) = stp ((gates.take 46).foldl (fun w g => w ++ [stp w g]) xs) (gates.getD 46 dflt) := gate_step xs hx 46 (by decide)
  rw [show (26 + 46 : ℕ) = 72 from rfl] at h
  rw [h, gd46, stp_and]
  rw [prefix_val xs 46 20 (by decide) (by omega), prefix_val xs 46 49 (by decide) (by omega)]

lemma vg47 (xs : List Bool) (hx : xs.length = 26) : val xs 73 = (val xs 21 && val xs 52) := by
  have h : val xs (26 + 47) = stp ((gates.take 47).foldl (fun w g => w ++ [stp w g]) xs) (gates.getD 47 dflt) := gate_step xs hx 47 (by decide)
  rw [show (26 + 47 : ℕ) = 73 from rfl] at h
  rw [h, gd47, stp_and]
  rw [prefix_val xs 47 21 (by decide) (by omega), prefix_val xs 47 52 (by decide) (by omega)]

lemma vg48 (xs : List Bool) (hx : xs.length = 26) : val xs 74 = (val xs 22 && val xs 55) := by
  have h : val xs (26 + 48) = stp ((gates.take 48).foldl (fun w g => w ++ [stp w g]) xs) (gates.getD 48 dflt) := gate_step xs hx 48 (by decide)
  rw [show (26 + 48 : ℕ) = 74 from rfl] at h
  rw [h, gd48, stp_and]
  rw [prefix_val xs 48 22 (by decide) (by omega), prefix_val xs 48 55 (by decide) (by omega)]

lemma vg49 (xs : List Bool) (hx : xs.length = 26) : val xs 75 = (val xs 23 && val xs 58) := by
  have h : val xs (26 + 49) = stp ((gates.take 49).foldl (fun w g => w ++ [stp w g]) xs) (gates.getD 49 dflt) := gate_step xs hx 49 (by decide)
  rw [show (26 + 49 : ℕ) = 75 from rfl] at h
  rw [h, gd49, stp_and]
  rw [prefix_val xs 49 23 (by decide) (by omega), prefix_val xs 49 58 (by decide) (by omega)]

lemma vg50 (xs : List Bool) (hx : xs.length = 26) : val xs 76 = (val xs 24 && val xs 61) := by
  have h : val xs (26 + 50) = stp ((gates.take 50).foldl (fun w g => w ++ [stp w g]) xs) (gates.getD 50 dflt) := gate_step xs hx 50 (by decide)
  rw [show (26 + 50 : ℕ) = 76 from rfl] at h
  rw [h, gd50, stp_and]
  rw [prefix_val xs 50 24 (by decide) (by omega), prefix_val xs 50 61 (by decide) (by omega)]

lemma vg51 (xs : List Bool) (hx : xs.length = 26) : val xs 77 = (val xs 25 && val xs 64) := by
  have h : val xs (26 + 51) = stp ((gates.take 51).foldl (fun w g => w ++ [stp w g]) xs) (gates.getD 51 dflt) := gate_step xs hx 51 (by decide)
  rw [show (26 + 51 : ℕ) = 77 from rfl] at h
  rw [h, gd51, stp_and]
  rw [prefix_val xs 51 25 (by decide) (by omega), prefix_val xs 51 64 (by decide) (by omega)]

lemma vg52 (xs : List Bool) (hx : xs.length = 26) : val xs 78 = (val xs 13 && val xs 28) := by
  have h : val xs (26 + 52) = stp ((gates.take 52).foldl (fun w g => w ++ [stp w g]) xs) (gates.getD 52 dflt) := gate_step xs hx 52 (by decide)
  rw [show (26 + 52 : ℕ) = 78 from rfl] at h
  rw [h, gd52, stp_and]
  rw [prefix_val xs 52 13 (by decide) (by omega), prefix_val xs 52 28 (by decide) (by omega)]

lemma vg53 (xs : List Bool) (hx : xs.length = 26) : val xs 79 = (val xs 65 && val xs 78) := by
  have h : val xs (26 + 53) = stp ((gates.take 53).foldl (fun w g => w ++ [stp w g]) xs) (gates.getD 53 dflt) := gate_step xs hx 53 (by decide)
  rw [show (26 + 53 : ℕ) = 79 from rfl] at h
  rw [h, gd53, stp_and]
  rw [prefix_val xs 53 65 (by decide) (by omega), prefix_val xs 53 78 (by decide) (by omega)]

lemma vg54 (xs : List Bool) (hx : xs.length = 26) : val xs 80 = (val xs 66 || val xs 67) := by
  have h : val xs (26 + 54) = stp ((gates.take 54).foldl (fun w g => w ++ [stp w g]) xs) (gates.getD 54 dflt) := gate_step xs hx 54 (by decide)
  rw [show (26 + 54 : ℕ) = 80 from rfl] at h
  rw [h, gd54, stp_or]
  rw [prefix_val xs 54 66 (by decide) (by omega), prefix_val xs 54 67 (by decide) (by omega)]

lemma vg55 (xs : List Bool) (hx : xs.length = 26) : val xs 81 = (val xs 80 || val xs 68) := by
  have h : val xs (26 + 55) = stp ((gates.take 55).foldl (fun w g => w ++ [stp w g]) xs) (gates.getD 55 dflt) := gate_step xs hx 55 (by decide)
  rw [show (26 + 55 : ℕ) = 81 from rfl] at h
  rw [h, gd55, stp_or]
  rw [prefix_val xs 55 80 (by decide) (by omega), prefix_val xs 55 68 (by decide) (by omega)]

lemma vg56 (xs : List Bool) (hx : xs.length = 26) : val xs 82 = (val xs 81 || val xs 69) := by
  have h : val xs (26 + 56) = stp ((gates.take 56).foldl (fun w g => w ++ [stp w g]) xs) (gates.getD 56 dflt) := gate_step xs hx 56 (by decide)
  rw [show (26 + 56 : ℕ) = 82 from rfl] at h
  rw [h, gd56, stp_or]
  rw [prefix_val xs 56 81 (by decide) (by omega), prefix_val xs 56 69 (by decide) (by omega)]

lemma vg57 (xs : List Bool) (hx : xs.length = 26) : val xs 83 = (val xs 82 || val xs 70) := by
  have h : val xs (26 + 57) = stp ((gates.take 57).foldl (fun w g => w ++ [stp w g]) xs) (gates.getD 57 dflt) := gate_step xs hx 57 (by decide)
  rw [show (26 + 57 : ℕ) = 83 from rfl] at h
  rw [h, gd57, stp_or]
  rw [prefix_val xs 57 82 (by decide) (by omega), prefix_val xs 57 70 (by decide) (by omega)]

lemma vg58 (xs : List Bool) (hx : xs.length = 26) : val xs 84 = (val xs 83 || val xs 71) := by
  have h : val xs (26 + 58) = stp ((gates.take 58).foldl (fun w g => w ++ [stp w g]) xs) (gates.getD 58 dflt) := gate_step xs hx 58 (by decide)
  rw [show (26 + 58 : ℕ) = 84 from rfl] at h
  rw [h, gd58, stp_or]
  rw [prefix_val xs 58 83 (by decide) (by omega), prefix_val xs 58 71 (by decide) (by omega)]

lemma vg59 (xs : List Bool) (hx : xs.length = 26) : val xs 85 = (val xs 84 || val xs 72) := by
  have h : val xs (26 + 59) = stp ((gates.take 59).foldl (fun w g => w ++ [stp w g]) xs) (gates.getD 59 dflt) := gate_step xs hx 59 (by decide)
  rw [show (26 + 59 : ℕ) = 85 from rfl] at h
  rw [h, gd59, stp_or]
  rw [prefix_val xs 59 84 (by decide) (by omega), prefix_val xs 59 72 (by decide) (by omega)]

lemma vg60 (xs : List Bool) (hx : xs.length = 26) : val xs 86 = (val xs 85 || val xs 73) := by
  have h : val xs (26 + 60) = stp ((gates.take 60).foldl (fun w g => w ++ [stp w g]) xs) (gates.getD 60 dflt) := gate_step xs hx 60 (by decide)
  rw [show (26 + 60 : ℕ) = 86 from rfl] at h
  rw [h, gd60, stp_or]
  rw [prefix_val xs 60 85 (by decide) (by omega), prefix_val xs 60 73 (by decide) (by omega)]

lemma vg61 (xs : List Bool) (hx : xs.length = 26) : val xs 87 = (val xs 86 || val xs 74) := by
  have h : val xs (26 + 61) = stp ((gates.take 61).foldl (fun w g => w ++ [stp w g]) xs) (gates.getD 61 dflt) := gate_step xs hx 61 (by decide)
  rw [show (26 + 61 : ℕ) = 87 from rfl] at h
  rw [h, gd61, stp_or]
  rw [prefix_val xs 61 86 (by decide) (by omega), prefix_val xs 61 74 (by decide) (by omega)]

lemma vg62 (xs : List Bool) (hx : xs.length = 26) : val xs 88 = (val xs 87 || val xs 75) := by
  have h : val xs (26 + 62) = stp ((gates.take 62).foldl (fun w g => w ++ [stp w g]) xs) (gates.getD 62 dflt) := gate_step xs hx 62 (by decide)
  rw [show (26 + 62 : ℕ) = 88 from rfl] at h
  rw [h, gd62, stp_or]
  rw [prefix_val xs 62 87 (by decide) (by omega), prefix_val xs 62 75 (by decide) (by omega)]

lemma vg63 (xs : List Bool) (hx : xs.length = 26) : val xs 89 = (val xs 88 || val xs 76) := by
  have h : val xs (26 + 63) = stp ((gates.take 63).foldl (fun w g => w ++ [stp w g]) xs) (gates.getD 63 dflt) := gate_step xs hx 63 (by decide)
  rw [show (26 + 63 : ℕ) = 89 from rfl] at h
  rw [h, gd63, stp_or]
  rw [prefix_val xs 63 88 (by decide) (by omega), prefix_val xs 63 76 (by decide) (by omega)]

lemma vg64 (xs : List Bool) (hx : xs.length = 26) : val xs 90 = (val xs 89 || val xs 77) := by
  have h : val xs (26 + 64) = stp ((gates.take 64).foldl (fun w g => w ++ [stp w g]) xs) (gates.getD 64 dflt) := gate_step xs hx 64 (by decide)
  rw [show (26 + 64 : ℕ) = 90 from rfl] at h
  rw [h, gd64, stp_or]
  rw [prefix_val xs 64 89 (by decide) (by omega), prefix_val xs 64 77 (by decide) (by omega)]

lemma vg65 (xs : List Bool) (hx : xs.length = 26) : val xs 91 = (val xs 79 || val xs 90) := by
  have h : val xs (26 + 65) = stp ((gates.take 65).foldl (fun w g => w ++ [stp w g]) xs) (gates.getD 65 dflt) := gate_step xs hx 65 (by decide)
  rw [show (26 + 65 : ℕ) = 91 from rfl] at h
  rw [h, gd65, stp_or]
  rw [prefix_val xs 65 79 (by decide) (by omega), prefix_val xs 65 90 (by decide) (by omega)]
def x2f (x4 : Fin 13 → Bool) (l : Fin 13) : Bool :=
  !(x4 l || x4 (l + (1 : Fin 13)) || x4 (l + (3 : Fin 13)) || x4 (l + (9 : Fin 13)))

def lf0 : Fin 13 := ⟨0, by decide⟩
def lf1 : Fin 13 := ⟨1, by decide⟩
def lf2 : Fin 13 := ⟨2, by decide⟩
def lf3 : Fin 13 := ⟨3, by decide⟩
def lf4 : Fin 13 := ⟨4, by decide⟩
def lf5 : Fin 13 := ⟨5, by decide⟩
def lf6 : Fin 13 := ⟨6, by decide⟩
def lf7 : Fin 13 := ⟨7, by decide⟩
def lf8 : Fin 13 := ⟨8, by decide⟩
def lf9 : Fin 13 := ⟨9, by decide⟩
def lf10 : Fin 13 := ⟨10, by decide⟩
def lf11 : Fin 13 := ⟨11, by decide⟩
def lf12 : Fin 13 := ⟨12, by decide⟩

def coverInp (x4 : Fin 13 → Bool) : List Bool :=
  List.ofFn fun (j : Fin 26) => Fin.addCases x4 (x2f x4) j

lemma cover_len (x4 : Fin 13 → Bool) : (coverInp x4).length = 26 := by
  simp [coverInp]

lemma ptl0 (x4 : Fin 13 → Bool) : val (coverInp x4) 0 = x4 lf0 := by
  rw [input_val _ 0 (by rw [cover_len]; omega)]
  simp [coverInp, List.getD_eq_getElem?_getD, Fin.addCases]
  rfl

lemma ptl1 (x4 : Fin 13 → Bool) : val (coverInp x4) 1 = x4 lf1 := by
  rw [input_val _ 1 (by rw [cover_len]; omega)]
  simp [coverInp, List.getD_eq_getElem?_getD, Fin.addCases]
  rfl

lemma ptl2 (x4 : Fin 13 → Bool) : val (coverInp x4) 2 = x4 lf2 := by
  rw [input_val _ 2 (by rw [cover_len]; omega)]
  simp [coverInp, List.getD_eq_getElem?_getD, Fin.addCases]
  rfl

lemma ptl3 (x4 : Fin 13 → Bool) : val (coverInp x4) 3 = x4 lf3 := by
  rw [input_val _ 3 (by rw [cover_len]; omega)]
  simp [coverInp, List.getD_eq_getElem?_getD, Fin.addCases]
  rfl

lemma ptl4 (x4 : Fin 13 → Bool) : val (coverInp x4) 4 = x4 lf4 := by
  rw [input_val _ 4 (by rw [cover_len]; omega)]
  simp [coverInp, List.getD_eq_getElem?_getD, Fin.addCases]
  rfl

lemma ptl5 (x4 : Fin 13 → Bool) : val (coverInp x4) 5 = x4 lf5 := by
  rw [input_val _ 5 (by rw [cover_len]; omega)]
  simp [coverInp, List.getD_eq_getElem?_getD, Fin.addCases]
  rfl

lemma ptl6 (x4 : Fin 13 → Bool) : val (coverInp x4) 6 = x4 lf6 := by
  rw [input_val _ 6 (by rw [cover_len]; omega)]
  simp [coverInp, List.getD_eq_getElem?_getD, Fin.addCases]
  rfl

lemma ptl7 (x4 : Fin 13 → Bool) : val (coverInp x4) 7 = x4 lf7 := by
  rw [input_val _ 7 (by rw [cover_len]; omega)]
  simp [coverInp, List.getD_eq_getElem?_getD, Fin.addCases]
  rfl

lemma ptl8 (x4 : Fin 13 → Bool) : val (coverInp x4) 8 = x4 lf8 := by
  rw [input_val _ 8 (by rw [cover_len]; omega)]
  simp [coverInp, List.getD_eq_getElem?_getD, Fin.addCases]
  rfl

lemma ptl9 (x4 : Fin 13 → Bool) : val (coverInp x4) 9 = x4 lf9 := by
  rw [input_val _ 9 (by rw [cover_len]; omega)]
  simp [coverInp, List.getD_eq_getElem?_getD, Fin.addCases]
  rfl

lemma ptl10 (x4 : Fin 13 → Bool) : val (coverInp x4) 10 = x4 lf10 := by
  rw [input_val _ 10 (by rw [cover_len]; omega)]
  simp [coverInp, List.getD_eq_getElem?_getD, Fin.addCases]
  rfl

lemma ptl11 (x4 : Fin 13 → Bool) : val (coverInp x4) 11 = x4 lf11 := by
  rw [input_val _ 11 (by rw [cover_len]; omega)]
  simp [coverInp, List.getD_eq_getElem?_getD, Fin.addCases]
  rfl

lemma ptl12 (x4 : Fin 13 → Bool) : val (coverInp x4) 12 = x4 lf12 := by
  rw [input_val _ 12 (by rw [cover_len]; omega)]
  simp [coverInp, List.getD_eq_getElem?_getD, Fin.addCases]
  rfl

lemma lnl0 (x4 : Fin 13 → Bool) : val (coverInp x4) 13 = x2f x4 lf0 := by
  rw [input_val _ 13 (by rw [cover_len]; omega)]
  simp [coverInp, List.getD_eq_getElem?_getD, Fin.addCases]
  rfl

lemma lnl1 (x4 : Fin 13 → Bool) : val (coverInp x4) 14 = x2f x4 lf1 := by
  rw [input_val _ 14 (by rw [cover_len]; omega)]
  simp [coverInp, List.getD_eq_getElem?_getD, Fin.addCases]
  rfl

lemma lnl2 (x4 : Fin 13 → Bool) : val (coverInp x4) 15 = x2f x4 lf2 := by
  rw [input_val _ 15 (by rw [cover_len]; omega)]
  simp [coverInp, List.getD_eq_getElem?_getD, Fin.addCases]
  rfl

lemma lnl3 (x4 : Fin 13 → Bool) : val (coverInp x4) 16 = x2f x4 lf3 := by
  rw [input_val _ 16 (by rw [cover_len]; omega)]
  simp [coverInp, List.getD_eq_getElem?_getD, Fin.addCases]
  rfl

lemma lnl4 (x4 : Fin 13 → Bool) : val (coverInp x4) 17 = x2f x4 lf4 := by
  rw [input_val _ 17 (by rw [cover_len]; omega)]
  simp [coverInp, List.getD_eq_getElem?_getD, Fin.addCases]
  rfl

lemma lnl5 (x4 : Fin 13 → Bool) : val (coverInp x4) 18 = x2f x4 lf5 := by
  rw [input_val _ 18 (by rw [cover_len]; omega)]
  simp [coverInp, List.getD_eq_getElem?_getD, Fin.addCases]
  rfl

lemma lnl6 (x4 : Fin 13 → Bool) : val (coverInp x4) 19 = x2f x4 lf6 := by
  rw [input_val _ 19 (by rw [cover_len]; omega)]
  simp [coverInp, List.getD_eq_getElem?_getD, Fin.addCases]
  rfl

lemma lnl7 (x4 : Fin 13 → Bool) : val (coverInp x4) 20 = x2f x4 lf7 := by
  rw [input_val _ 20 (by rw [cover_len]; omega)]
  simp [coverInp, List.getD_eq_getElem?_getD, Fin.addCases]
  rfl

lemma lnl8 (x4 : Fin 13 → Bool) : val (coverInp x4) 21 = x2f x4 lf8 := by
  rw [input_val _ 21 (by rw [cover_len]; omega)]
  simp [coverInp, List.getD_eq_getElem?_getD, Fin.addCases]
  rfl

lemma lnl9 (x4 : Fin 13 → Bool) : val (coverInp x4) 22 = x2f x4 lf9 := by
  rw [input_val _ 22 (by rw [cover_len]; omega)]
  simp [coverInp, List.getD_eq_getElem?_getD, Fin.addCases]
  rfl

lemma lnl10 (x4 : Fin 13 → Bool) : val (coverInp x4) 23 = x2f x4 lf10 := by
  rw [input_val _ 23 (by rw [cover_len]; omega)]
  simp [coverInp, List.getD_eq_getElem?_getD, Fin.addCases]
  rfl

lemma lnl11 (x4 : Fin 13 → Bool) : val (coverInp x4) 24 = x2f x4 lf11 := by
  rw [input_val _ 24 (by rw [cover_len]; omega)]
  simp [coverInp, List.getD_eq_getElem?_getD, Fin.addCases]
  rfl

lemma lnl12 (x4 : Fin 13 → Bool) : val (coverInp x4) 25 = x2f x4 lf12 := by
  rw [input_val _ 25 (by rw [cover_len]; omega)]
  simp [coverInp, List.getD_eq_getElem?_getD, Fin.addCases]
  rfl

lemma mlineR0 (xs : List Bool) (hx : xs.length = 26) :
    val xs 28 = (((val xs 0 || val xs 1) || val xs 3) || val xs 9) := by
  rw [vg2 xs hx, vg1 xs hx, vg0 xs hx]

lemma mlineR1 (xs : List Bool) (hx : xs.length = 26) :
    val xs 31 = (((val xs 1 || val xs 2) || val xs 4) || val xs 10) := by
  rw [vg5 xs hx, vg4 xs hx, vg3 xs hx]

lemma mlineR2 (xs : List Bool) (hx : xs.length = 26) :
    val xs 34 = (((val xs 2 || val xs 3) || val xs 5) || val xs 11) := by
  rw [vg8 xs hx, vg7 xs hx, vg6 xs hx]

lemma mlineR3 (xs : List Bool) (hx : xs.length = 26) :
    val xs 37 = (((val xs 3 || val xs 4) || val xs 6) || val xs 12) := by
  rw [vg11 xs hx, vg10 xs hx, vg9 xs hx]

lemma mlineR4 (xs : List Bool) (hx : xs.length = 26) :
    val xs 40 = (((val xs 4 || val xs 5) || val xs 7) || val xs 0) := by
  rw [vg14 xs hx, vg13 xs hx, vg12 xs hx]

lemma mlineR5 (xs : List Bool) (hx : xs.length = 26) :
    val xs 43 = (((val xs 5 || val xs 6) || val xs 8) || val xs 1) := by
  rw [vg17 xs hx, vg16 xs hx, vg15 xs hx]

lemma mlineR6 (xs : List Bool) (hx : xs.length = 26) :
    val xs 46 = (((val xs 6 || val xs 7) || val xs 9) || val xs 2) := by
  rw [vg20 xs hx, vg19 xs hx, vg18 xs hx]

lemma mlineR7 (xs : List Bool) (hx : xs.length = 26) :
    val xs 49 = (((val xs 7 || val xs 8) || val xs 10) || val xs 3) := by
  rw [vg23 xs hx, vg22 xs hx, vg21 xs hx]

lemma mlineR8 (xs : List Bool) (hx : xs.length = 26) :
    val xs 52 = (((val xs 8 || val xs 9) || val xs 11) || val xs 4) := by
  rw [vg26 xs hx, vg25 xs hx, vg24 xs hx]

lemma mlineR9 (xs : List Bool) (hx : xs.length = 26) :
    val xs 55 = (((val xs 9 || val xs 10) || val xs 12) || val xs 5) := by
  rw [vg29 xs hx, vg28 xs hx, vg27 xs hx]

lemma mlineR10 (xs : List Bool) (hx : xs.length = 26) :
    val xs 58 = (((val xs 10 || val xs 11) || val xs 0) || val xs 6) := by
  rw [vg32 xs hx, vg31 xs hx, vg30 xs hx]

lemma mlineR11 (xs : List Bool) (hx : xs.length = 26) :
    val xs 61 = (((val xs 11 || val xs 12) || val xs 1) || val xs 7) := by
  rw [vg35 xs hx, vg34 xs hx, vg33 xs hx]

lemma mlineR12 (xs : List Bool) (hx : xs.length = 26) :
    val xs 64 = (((val xs 12 || val xs 0) || val xs 2) || val xs 8) := by
  rw [vg38 xs hx, vg37 xs hx, vg36 xs hx]

lemma Mline0 (x4 : Fin 13 → Bool) :
    val (coverInp x4) 28 = (((x4 lf0 || x4 lf1) || x4 lf3) || x4 lf9) := by
  rw [mlineR0 (coverInp x4) (cover_len x4)]
  rw [ptl0 x4, ptl1 x4, ptl3 x4, ptl9 x4]

lemma Mline1 (x4 : Fin 13 → Bool) :
    val (coverInp x4) 31 = (((x4 lf1 || x4 lf2) || x4 lf4) || x4 lf10) := by
  rw [mlineR1 (coverInp x4) (cover_len x4)]
  rw [ptl1 x4, ptl2 x4, ptl4 x4, ptl10 x4]

lemma Mline2 (x4 : Fin 13 → Bool) :
    val (coverInp x4) 34 = (((x4 lf2 || x4 lf3) || x4 lf5) || x4 lf11) := by
  rw [mlineR2 (coverInp x4) (cover_len x4)]
  rw [ptl2 x4, ptl3 x4, ptl5 x4, ptl11 x4]

lemma Mline3 (x4 : Fin 13 → Bool) :
    val (coverInp x4) 37 = (((x4 lf3 || x4 lf4) || x4 lf6) || x4 lf12) := by
  rw [mlineR3 (coverInp x4) (cover_len x4)]
  rw [ptl3 x4, ptl4 x4, ptl6 x4, ptl12 x4]

lemma Mline4 (x4 : Fin 13 → Bool) :
    val (coverInp x4) 40 = (((x4 lf4 || x4 lf5) || x4 lf7) || x4 lf0) := by
  rw [mlineR4 (coverInp x4) (cover_len x4)]
  rw [ptl4 x4, ptl5 x4, ptl7 x4, ptl0 x4]

lemma Mline5 (x4 : Fin 13 → Bool) :
    val (coverInp x4) 43 = (((x4 lf5 || x4 lf6) || x4 lf8) || x4 lf1) := by
  rw [mlineR5 (coverInp x4) (cover_len x4)]
  rw [ptl5 x4, ptl6 x4, ptl8 x4, ptl1 x4]

lemma Mline6 (x4 : Fin 13 → Bool) :
    val (coverInp x4) 46 = (((x4 lf6 || x4 lf7) || x4 lf9) || x4 lf2) := by
  rw [mlineR6 (coverInp x4) (cover_len x4)]
  rw [ptl6 x4, ptl7 x4, ptl9 x4, ptl2 x4]

lemma Mline7 (x4 : Fin 13 → Bool) :
    val (coverInp x4) 49 = (((x4 lf7 || x4 lf8) || x4 lf10) || x4 lf3) := by
  rw [mlineR7 (coverInp x4) (cover_len x4)]
  rw [ptl7 x4, ptl8 x4, ptl10 x4, ptl3 x4]

lemma Mline8 (x4 : Fin 13 → Bool) :
    val (coverInp x4) 52 = (((x4 lf8 || x4 lf9) || x4 lf11) || x4 lf4) := by
  rw [mlineR8 (coverInp x4) (cover_len x4)]
  rw [ptl8 x4, ptl9 x4, ptl11 x4, ptl4 x4]

lemma Mline9 (x4 : Fin 13 → Bool) :
    val (coverInp x4) 55 = (((x4 lf9 || x4 lf10) || x4 lf12) || x4 lf5) := by
  rw [mlineR9 (coverInp x4) (cover_len x4)]
  rw [ptl9 x4, ptl10 x4, ptl12 x4, ptl5 x4]

lemma Mline10 (x4 : Fin 13 → Bool) :
    val (coverInp x4) 58 = (((x4 lf10 || x4 lf11) || x4 lf0) || x4 lf6) := by
  rw [mlineR10 (coverInp x4) (cover_len x4)]
  rw [ptl10 x4, ptl11 x4, ptl0 x4, ptl6 x4]

lemma Mline11 (x4 : Fin 13 → Bool) :
    val (coverInp x4) 61 = (((x4 lf11 || x4 lf12) || x4 lf1) || x4 lf7) := by
  rw [mlineR11 (coverInp x4) (cover_len x4)]
  rw [ptl11 x4, ptl12 x4, ptl1 x4, ptl7 x4]

lemma Mline12 (x4 : Fin 13 → Bool) :
    val (coverInp x4) 64 = (((x4 lf12 || x4 lf0) || x4 lf2) || x4 lf8) := by
  rw [mlineR12 (coverInp x4) (cover_len x4)]
  rw [ptl12 x4, ptl0 x4, ptl2 x4, ptl8 x4]

lemma tline0 (x4 : Fin 13 → Bool) : val (coverInp x4) 65 = false := by
  rw [vg39 (coverInp x4) (cover_len x4), lnl0 x4, Mline0 x4]
  have hP : x2f x4 lf0 = !(((x4 lf0 || x4 lf1) || x4 lf3) || x4 lf9) := rfl
  rw [hP, nand_self]

lemma tline1 (x4 : Fin 13 → Bool) : val (coverInp x4) 66 = false := by
  rw [vg40 (coverInp x4) (cover_len x4), lnl1 x4, Mline1 x4]
  have hP : x2f x4 lf1 = !(((x4 lf1 || x4 lf2) || x4 lf4) || x4 lf10) := rfl
  rw [hP, nand_self]

lemma tline2 (x4 : Fin 13 → Bool) : val (coverInp x4) 67 = false := by
  rw [vg41 (coverInp x4) (cover_len x4), lnl2 x4, Mline2 x4]
  have hP : x2f x4 lf2 = !(((x4 lf2 || x4 lf3) || x4 lf5) || x4 lf11) := rfl
  rw [hP, nand_self]

lemma tline3 (x4 : Fin 13 → Bool) : val (coverInp x4) 68 = false := by
  rw [vg42 (coverInp x4) (cover_len x4), lnl3 x4, Mline3 x4]
  have hP : x2f x4 lf3 = !(((x4 lf3 || x4 lf4) || x4 lf6) || x4 lf12) := rfl
  rw [hP, nand_self]

lemma tline4 (x4 : Fin 13 → Bool) : val (coverInp x4) 69 = false := by
  rw [vg43 (coverInp x4) (cover_len x4), lnl4 x4, Mline4 x4]
  have hP : x2f x4 lf4 = !(((x4 lf4 || x4 lf5) || x4 lf7) || x4 lf0) := rfl
  rw [hP, nand_self]

lemma tline5 (x4 : Fin 13 → Bool) : val (coverInp x4) 70 = false := by
  rw [vg44 (coverInp x4) (cover_len x4), lnl5 x4, Mline5 x4]
  have hP : x2f x4 lf5 = !(((x4 lf5 || x4 lf6) || x4 lf8) || x4 lf1) := rfl
  rw [hP, nand_self]

lemma tline6 (x4 : Fin 13 → Bool) : val (coverInp x4) 71 = false := by
  rw [vg45 (coverInp x4) (cover_len x4), lnl6 x4, Mline6 x4]
  have hP : x2f x4 lf6 = !(((x4 lf6 || x4 lf7) || x4 lf9) || x4 lf2) := rfl
  rw [hP, nand_self]

lemma tline7 (x4 : Fin 13 → Bool) : val (coverInp x4) 72 = false := by
  rw [vg46 (coverInp x4) (cover_len x4), lnl7 x4, Mline7 x4]
  have hP : x2f x4 lf7 = !(((x4 lf7 || x4 lf8) || x4 lf10) || x4 lf3) := rfl
  rw [hP, nand_self]

lemma tline8 (x4 : Fin 13 → Bool) : val (coverInp x4) 73 = false := by
  rw [vg47 (coverInp x4) (cover_len x4), lnl8 x4, Mline8 x4]
  have hP : x2f x4 lf8 = !(((x4 lf8 || x4 lf9) || x4 lf11) || x4 lf4) := rfl
  rw [hP, nand_self]

lemma tline9 (x4 : Fin 13 → Bool) : val (coverInp x4) 74 = false := by
  rw [vg48 (coverInp x4) (cover_len x4), lnl9 x4, Mline9 x4]
  have hP : x2f x4 lf9 = !(((x4 lf9 || x4 lf10) || x4 lf12) || x4 lf5) := rfl
  rw [hP, nand_self]

lemma tline10 (x4 : Fin 13 → Bool) : val (coverInp x4) 75 = false := by
  rw [vg49 (coverInp x4) (cover_len x4), lnl10 x4, Mline10 x4]
  have hP : x2f x4 lf10 = !(((x4 lf10 || x4 lf11) || x4 lf0) || x4 lf6) := rfl
  rw [hP, nand_self]

lemma tline11 (x4 : Fin 13 → Bool) : val (coverInp x4) 76 = false := by
  rw [vg50 (coverInp x4) (cover_len x4), lnl11 x4, Mline11 x4]
  have hP : x2f x4 lf11 = !(((x4 lf11 || x4 lf12) || x4 lf1) || x4 lf7) := rfl
  rw [hP, nand_self]

lemma tline12 (x4 : Fin 13 → Bool) : val (coverInp x4) 77 = false := by
  rw [vg51 (coverInp x4) (cover_len x4), lnl12 x4, Mline12 x4]
  have hP : x2f x4 lf12 = !(((x4 lf12 || x4 lf0) || x4 lf2) || x4 lf8) := rfl
  rw [hP, nand_self]

lemma t0b (x4 : Fin 13 → Bool) : val (coverInp x4) 78 = false := by
  rw [vg52 (coverInp x4) (cover_len x4), lnl0 x4, Mline0 x4]
  have hP : x2f x4 lf0 = !(((x4 lf0 || x4 lf1) || x4 lf3) || x4 lf9) := rfl
  rw [hP, nand_self]

lemma cover_outF (x4 : Fin 13 → Bool) : val (coverInp x4) 91 = false := by
  rw [vg65 (coverInp x4) (cover_len x4), vg53 (coverInp x4) (cover_len x4)]
  rw [vg64 (coverInp x4) (cover_len x4), vg63 (coverInp x4) (cover_len x4), vg62 (coverInp x4) (cover_len x4), vg61 (coverInp x4) (cover_len x4), vg60 (coverInp x4) (cover_len x4), vg59 (coverInp x4) (cover_len x4), vg58 (coverInp x4) (cover_len x4), vg57 (coverInp x4) (cover_len x4), vg56 (coverInp x4) (cover_len x4), vg55 (coverInp x4) (cover_len x4), vg54 (coverInp x4) (cover_len x4)]
  rw [tline0, t0b, tline1, tline2, tline3, tline4, tline5, tline6, tline7, tline8, tline9, tline10, tline11, tline12]
  rfl

lemma cover_eval (x4 : Fin 13 → Bool) :
    circ.eval (List.ofFn fun (x6 : Fin 26) => Fin.addCases x4 (x2f x4) x6) = false := by
  have h1 : circ.eval (List.ofFn fun (x6 : Fin 26) => Fin.addCases x4 (x2f x4) x6) = val (coverInp x4) 91 := rfl
  rw [h1]
  exact cover_outF x4

lemma edge_ok :
    ∀ (x4 x5 : Fin 13), (x4 = x5 ∨ x4 = x5 + (1 : Fin 13) ∨ x4 = x5 + (3 : Fin 13) ∨ x4 = x5 + (9 : Fin 13)) →
      circ.eval (List.ofFn fun (x7 : Fin 26) => Fin.addCases (fun (x8 : Fin 13) => Decidable.decide (x8 = x4)) (fun (x8 : Fin 13) => Decidable.decide (x8 = x5)) x7) = Bool.true := by
  intro p l
  fin_cases p <;> fin_cases l <;> decide +kernel

def liftWireT : ℕ → Bool := fun j =>
  match j with
  | 0 => true
  | 1 => false
  | 2 => false
  | 3 => false
  | 4 => false
  | 5 => false
  | 6 => false
  | 7 => false
  | 8 => false
  | 9 => false
  | 10 => false
  | 11 => false
  | 12 => false
  | 13 => false
  | 14 => false
  | 15 => false
  | 16 => false
  | 17 => false
  | 18 => false
  | 19 => false
  | 20 => false
  | 21 => false
  | 22 => false
  | 23 => false
  | 24 => false
  | 25 => false
  | 26 => true
  | 27 => true
  | 28 => true
  | 29 => false
  | 30 => false
  | 31 => false
  | 32 => false
  | 33 => false
  | 34 => false
  | 35 => false
  | 36 => false
  | 37 => false
  | 38 => false
  | 39 => false
  | 40 => true
  | 41 => false
  | 42 => false
  | 43 => false
  | 44 => false
  | 45 => false
  | 46 => false
  | 47 => false
  | 48 => false
  | 49 => false
  | 50 => false
  | 51 => false
  | 52 => false
  | 53 => false
  | 54 => false
  | 55 => false
  | 56 => false
  | 57 => true
  | 58 => true
  | 59 => false
  | 60 => false
  | 61 => false
  | 62 => true
  | 63 => true
  | 64 => true
  | 65 => true
  | 66 => false
  | 67 => false
  | 68 => false
  | 69 => false
  | 70 => false
  | 71 => false
  | 72 => false
  | 73 => false
  | 74 => false
  | 75 => false
  | 76 => false
  | 77 => false
  | 78 => true
  | 79 => false
  | 80 => false
  | 81 => false
  | 82 => false
  | 83 => false
  | 84 => false
  | 85 => false
  | 86 => false
  | 87 => false
  | 88 => false
  | 89 => false
  | 90 => false
  | 91 => false
  | _ => false

def liftWireF : ℕ → Bool := fun j =>
  match j with
  | 0 => false
  | 1 => false
  | 2 => false
  | 3 => false
  | 4 => false
  | 5 => false
  | 6 => false
  | 7 => false
  | 8 => false
  | 9 => false
  | 10 => false
  | 11 => false
  | 12 => false
  | 13 => true
  | 14 => false
  | 15 => false
  | 16 => false
  | 17 => false
  | 18 => false
  | 19 => false
  | 20 => false
  | 21 => false
  | 22 => false
  | 23 => false
  | 24 => false
  | 25 => false
  | 26 => false
  | 27 => false
  | 28 => false
  | 29 => false
  | 30 => false
  | 31 => false
  | 32 => false
  | 33 => false
  | 34 => false
  | 35 => false
  | 36 => false
  | 37 => false
  | 38 => false
  | 39 => false
  | 40 => false
  | 41 => false
  | 42 => false
  | 43 => false
  | 44 => false
  | 45 => false
  | 46 => false
  | 47 => false
  | 48 => false
  | 49 => false
  | 50 => false
  | 51 => false
  | 52 => false
  | 53 => false
  | 54 => false
  | 55 => false
  | 56 => false
  | 57 => false
  | 58 => false
  | 59 => false
  | 60 => false
  | 61 => false
  | 62 => false
  | 63 => false
  | 64 => false
  | 65 => true
  | 66 => false
  | 67 => false
  | 68 => false
  | 69 => false
  | 70 => false
  | 71 => false
  | 72 => false
  | 73 => false
  | 74 => false
  | 75 => false
  | 76 => false
  | 77 => false
  | 78 => true
  | 79 => false
  | 80 => false
  | 81 => false
  | 82 => false
  | 83 => false
  | 84 => false
  | 85 => false
  | 86 => false
  | 87 => false
  | 88 => false
  | 89 => false
  | 90 => false
  | 91 => false
  | _ => false

def liftWire (b : Bool) : ℕ → Bool := if b then liftWireT else liftWireF

def liftStep (other : List Bool) (w : ℕ → Bool) (g : Gate) : Bool :=
  match g.op with
  | GateOp.and =>
      (other.getD (g.inputs.getD 0 0) false && w (g.inputs.getD 1 0)) ||
        (w (g.inputs.getD 0 0) && other.getD (g.inputs.getD 1 0) false)
  | _ => (w (g.inputs.getD 0 0) || w (g.inputs.getD 1 0))

lemma liftStep_and (other : List Bool) (w : ℕ → Bool) (a c : ℕ) :
    liftStep other w ⟨GateOp.and, [a, c]⟩ = ((other.getD a false && w c) || (w a && other.getD c false)) := by
  rfl

lemma liftStep_or (other : List Bool) (w : ℕ → Bool) (a c : ℕ) :
    liftStep other w ⟨GateOp.or, [a, c]⟩ = (w a || w c) := by
  rfl

lemma lift_prefix_true : ∀ i : Fin (26 : ℕ), liftWireT i.val = Decidable.decide (i.val = (0 : ℕ)) := by
  decide +kernel

lemma lift_prefix_false : ∀ i : Fin (26 : ℕ), liftWireF i.val = Decidable.decide (i.val = (13 : ℕ)) := by
  decide +kernel

lemma lift_rec_true : ∀ i : Fin (66 : ℕ),
    liftWireT (26 + i.val) = liftStep (circ.wires (List.ofFn fun (x12 : Fin (26 : ℕ)) => Decidable.decide (↑x12 = if true = Bool.true then (13 : ℕ) else (0 : ℕ)))) liftWireT (gates.getD i.val dflt) := by
  decide +kernel

lemma lift_rec_false : ∀ i : Fin (66 : ℕ),
    liftWireF (26 + i.val) = liftStep (circ.wires (List.ofFn fun (x12 : Fin (26 : ℕ)) => Decidable.decide (↑x12 = if false = Bool.true then (13 : ℕ) else (0 : ℕ)))) liftWireF (gates.getD i.val dflt) := by
  decide +kernel

lemma lift_out_true : liftWireT (91 : ℕ) = false := by decide +kernel

lemma lift_out_false : liftWireF (91 : ℕ) = false := by decide +kernel

lemma lift_prefix (b : Bool) :
    ∀ i, i < (26 : ℕ) → liftWire b i = Decidable.decide (i = if b = Bool.true then (0 : ℕ) else (13 : ℕ)) := by
  cases b
  · intro i hi
    simpa [liftWire] using lift_prefix_false ⟨i, hi⟩
  · intro i hi
    simpa [liftWire] using lift_prefix_true ⟨i, hi⟩

lemma lift_rec (b : Bool) :
    ∀ i : Fin (66 : ℕ),
      liftWire b (26 + i.val) = liftStep (circ.wires (List.ofFn fun (x12 : Fin (26 : ℕ)) => Decidable.decide (↑x12 = if b = Bool.true then (13 : ℕ) else (0 : ℕ)))) (liftWire b) (gates.getD i.val dflt) := by
  cases b
  · exact lift_rec_false
  · exact lift_rec_true

lemma lift_out (b : Bool) : liftWire b (91 : ℕ) = false := by
  cases b
  · exact lift_out_false
  · exact lift_out_true

end PEqualNP.Outside.L_meta_99198_aux
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem PEqualNP.Outside.L_meta_99198 :
  have x1 : Fin (13 : ℕ) → Fin (13 : ℕ) → Prop := fun (x1 x2 : Fin (13 : ℕ)) => x1 = x2 ∨ x1 = x2 + (1 : Fin (13 : ℕ)) ∨ x1 = x2 + (3 : Fin (13 : ℕ)) ∨ x1 = x2 + (9 : Fin (13 : ℕ)); have x2 : (Fin (13 : ℕ) → Bool) → Fin (13 : ℕ) → Bool := fun (x2 : Fin (13 : ℕ) → Bool) (x3 : Fin (13 : ℕ)) => !(x2 x3 || x2 (x3 + (1 : Fin (13 : ℕ))) || x2 (x3 + (3 : Fin (13 : ℕ))) || x2 (x3 + (9 : Fin (13 : ℕ)))); ∃ (x3 : PEqualNP.CircuitLowerBounds.Circuit), x3.size ≤ (67 : ℕ) ∧ PEqualNP.TopForm.IsAO2 (26 : ℕ) x3 ∧ (∀ x4 ∈ x3.gates, x4.inputs.Nodup) ∧ (∀ (x4 x5 : Fin (13 : ℕ)), x1 x4 x5 → x3.eval (List.ofFn fun (x7 : Fin ((13 : ℕ) + (13 : ℕ))) => Fin.addCases (fun (x8 : Fin (13 : ℕ)) => Decidable.decide (x8 = x4)) (fun (x8 : Fin (13 : ℕ)) => Decidable.decide (x8 = x5)) x7) = Bool.true) ∧ (∀ (x4 : Fin (13 : ℕ) → Bool), (∀ (x5 : Fin (13 : ℕ)), x4 x5 = Bool.false → ∃ (x7 : Fin (13 : ℕ)), x1 x5 x7 ∧ x2 x4 x7 = Bool.true) → x3.eval (List.ofFn fun (x6 : Fin ((13 : ℕ) + (13 : ℕ))) => Fin.addCases x4 (x2 x4) x6) = Bool.false) ∧ ∀ (x4 : Bool), ∃ (x5 : ℕ → Bool), (∀ x6 < (26 : ℕ), x5 x6 = Decidable.decide (x6 = if x4 = Bool.true then (0 : ℕ) else (13 : ℕ))) ∧ (∀ (x6 : ℕ) (x7 : PEqualNP.CircuitLowerBounds.Gate) (x8 x9 : ℕ), x3.gates[x6]? = Option.some x7 → x7.inputs = [x8, x9] → have x12 : List Bool := x3.wires (List.ofFn fun (x12 : Fin (26 : ℕ)) => Decidable.decide (↑x12 = if x4 = Bool.true then (13 : ℕ) else (0 : ℕ))); (x7.op = PEqualNP.CircuitLowerBounds.GateOp.and → x5 ((26 : ℕ) + x6) = (x12.getD x8 Bool.false && x5 x9 || x5 x8 && x12.getD x9 Bool.false)) ∧ (x7.op = PEqualNP.CircuitLowerBounds.GateOp.or → x5 ((26 : ℕ) + x6) = (x5 x8 || x5 x9))) ∧ x5 x3.output = Bool.false := by
  refine ⟨PEqualNP.Outside.L_meta_99198_aux.circ, PEqualNP.Outside.L_meta_99198_aux.size_ok, PEqualNP.Outside.L_meta_99198_aux.ao2_ok, PEqualNP.Outside.L_meta_99198_aux.nodup_ok, ?_, ?_, ?_⟩
  · intro p l h
    exact PEqualNP.Outside.L_meta_99198_aux.edge_ok p l h
  · intro x4 _
    exact PEqualNP.Outside.L_meta_99198_aux.cover_eval x4
  · intro b
    refine ⟨PEqualNP.Outside.L_meta_99198_aux.liftWire b, PEqualNP.Outside.L_meta_99198_aux.lift_prefix b, ?_, ?_⟩
    · intro i g a c h1 h2
      have hlen : List.length PEqualNP.Outside.L_meta_99198_aux.gates = 66 := by decide
      have hi : i < 66 := by
        obtain ⟨hh, _⟩ := List.getElem?_eq_some_iff.mp h1
        have hh2 : i < List.length PEqualNP.Outside.L_meta_99198_aux.gates := hh
        rw [hlen] at hh2
        exact hh2
      have h1b : PEqualNP.Outside.L_meta_99198_aux.gates[i]? = some g := h1
      have hgd : List.getD PEqualNP.Outside.L_meta_99198_aux.gates i PEqualNP.Outside.L_meta_99198_aux.dflt = g := by
        rw [List.getD_eq_getElem?_getD, h1b]
        rfl
      have hrec : PEqualNP.Outside.L_meta_99198_aux.liftWire b (26 + i) = PEqualNP.Outside.L_meta_99198_aux.liftStep (PEqualNP.CircuitLowerBounds.Circuit.wires PEqualNP.Outside.L_meta_99198_aux.circ (List.ofFn fun (x12 : Fin (26 : ℕ)) => Decidable.decide (↑x12 = if b = Bool.true then (13 : ℕ) else (0 : ℕ)))) (PEqualNP.Outside.L_meta_99198_aux.liftWire b) g := by
        have h := PEqualNP.Outside.L_meta_99198_aux.lift_rec b ⟨i, hi⟩
        rw [hgd] at h
        exact h
      constructor
      · intro hop
        have hg : g = ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [a, c]⟩ := by
          have h0 : g = ⟨g.op, g.inputs⟩ := rfl
          rw [h0, hop, h2]
        rw [hrec, hg, PEqualNP.Outside.L_meta_99198_aux.liftStep_and]
      · intro hop
        have hg : g = ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [a, c]⟩ := by
          have h0 : g = ⟨g.op, g.inputs⟩ := rfl
          rw [h0, hop, h2]
        rw [hrec, hg, PEqualNP.Outside.L_meta_99198_aux.liftStep_or]
    · exact PEqualNP.Outside.L_meta_99198_aux.lift_out b
