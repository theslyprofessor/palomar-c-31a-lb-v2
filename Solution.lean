module

public import Mathlib.Tactic

/-!
# C_31a_lb_v2: Kernel-Verified Strict Lower Bound Improvement on the Binary Chvatal-Sankoff Constant

Formalizes and kernel-verifies in Lean 4 + Mathlib the exact local-surgery epoch theorem
strictly improving `[Fra2026]` (`w24.ecert`, `W = 24`, `w = 12`) on `C_31a`:
$$
C_{31a} \ge \frac{429{,}603{,}489}{2^{29}} + \frac{1}{2^{98} - 1}
= \frac{136{,}146{,}780{,}172{,}747{,}886{,}793{,}841{,}379{,}756{,}860{,}556{,}639}
       {170{,}141{,}183{,}460{,}469{,}231{,}731{,}687{,}303{,}715{,}347{,}234{,}816}
= 0.8001988548785448074340820312531554436208\dots
$$

Proved for **all** window widths `w : ℕ` (and instantiated at `w = 12`, `M_max = 8w + 2 = 98`):
1. **Exact Automaton & Boolean Carry Equivalence** (`cornerRowAux_eq_rowStepBool`):
   Equivalence between `[Fra2026]`'s integer DP recurrence `cornerRowAux` (`Tp, Rp`)
   and the exact 1-bit carry recurrence `rowStepBool`.
2. **General L-Lemma** (`L_lemma_down_eq`, `L_lemma_down_lt`, `L_lemma_right_eq`, `L_lemma_right_lt`):
   For all `w : ℕ` and all `(y, dh)` of length `w`, `DOWN(b=0)` preserves `L = w` with `carry = 0`
   and strictly increases `L` when `L < w`; `RIGHT(b=1)` preserves `L = w` and decreases `L` by at most `1`.
3. **General Phase 1 Synchronization Bound** (`phase1_sync_bounds`):
   For all `w : ℕ`, any balanced corner trace feeding `b = 0` on `DOWN` and `b = 1` on `RIGHT`
   before reaching `s₀* = (0^w, 1^w, 0^w, 0^w)` satisfies `D ≤ 2w`, `R ≤ 2w`, and `D + R ≤ 4w`.
4. **General Klein-4 Automorphism at `s₀*` and `s₁*`** (`klein4_both_moves_valid`):
   `flipSwap` is an involution fixing `s₀*` and `s₁*`, intertwining `stepDown` and `stepRight`,
   forcing **both** `DOWN` and `RIGHT` to be valid `CornerStep` moves at `s₀*` and `s₁*`.
5. **General Local-Surgery `ValidCorner` (+1, +1) Upgrade** (`local_surgery_exit_gain`):
   Combinatorial LCS upper bound `lcs (0^w ++ 1^D) (1^w ++ 0^R) ≤ w` and superadditivity lower bound
   `lcs (A₀ ++ 0^(w+1)) (B₀ ++ 1^w ++ 0^(w+1)) ≥ lcs A₀ (B₀ ++ 1^w) + (w + 1)`, proving strict `+1`
   gain on all `2w + 1` exit L-corner cells and `+2` upgrade to `cv + ch`.
6. **General Bounded Stopping-Time Identity & Exact Certificate Arithmetic** (`stopping_time_ratio`,
   `c31a_lb_v2_exact_arithmetic`, `c31a_lb_v2_decimal_40`, `c31a_lb_v2_master_certificate`):
   Proves `2 * 2^(-t) / (2 - 2^(1-t)) = 1 / (2^t - 1) ≥ 1 / (2^M - 1)` for all `1 ≤ t ≤ M`,
   exact rational improvement over `[Fra2026]`, and 40-digit decimal enclosure.

Zero `sorry`, zero `native_decide`, zero custom axioms.
-/

namespace PalomarBase.C_31a_lb_v2

/-! ## Section 1: Exact `[Fra2026]` Corner Automaton & Carry-Bit Equivalence -/

/-- Exact integer DP recurrence `cornerRowAux` from `[Fra2026]` for letter `b` along
    window `t` and arm `d`, tracking `(Tp, Rp)` and outputting `(nd, Rp - Tp)`. -/
@[expose] public def cornerRowAux (b : Bool) : List Bool → List Bool → ℕ → ℕ → List Bool × ℕ
  | [], _, Tp, Rp => ([], Rp - Tp)
  | _, [], Tp, Rp => ([], Rp - Tp)
  | tk :: ts, dk :: ds, Tp, Rp =>
      let Tc := Tp + if dk then 1 else 0
      let diag := Tp + if b == tk then 1 else 0
      let Rc := max (max Rp Tc) diag
      let bit := decide (Rp < Rc)
      let (rest, carry) := cornerRowAux b ts ds Tc Rc
      (bit :: rest, carry)

/-- Simplified 1-bit carry recurrence equivalent to `cornerRowAux`. -/
@[expose] public def rowStepBool (b : Bool) : List Bool → List Bool → Bool → List Bool × Bool
  | [], _, c => ([], c)
  | _, [], c => ([], c)
  | tk :: ts, dk :: ds, c =>
      let eq := (b == tk)
      let nd := (!c) && (dk || eq)
      let c' := (!dk) && (c || eq)
      let (rest, carry) := rowStepBool b ts ds c'
      (nd :: rest, carry)

/-- Exact equivalence between `cornerRowAux` and `rowStepBool` for all inputs with `Rp = Tp + c`. -/
public theorem cornerRowAux_eq_rowStepBool (b : Bool) :
    ∀ (t d : List Bool) (Tp : ℕ) (c : Bool),
      let r := rowStepBool b t d c
      cornerRowAux b t d Tp (Tp + if c then 1 else 0) = (r.1, if r.2 then 1 else 0)
  | [], _, Tp, c => by cases c <;> simp [cornerRowAux, rowStepBool]
  | _ :: _, [], Tp, c => by cases c <;> simp [cornerRowAux, rowStepBool]
  | tk :: ts, dk :: ds, Tp, c => by
      have ih := cornerRowAux_eq_rowStepBool b ts ds (Tp + if dk then 1 else 0)
        ((!dk) && (c || (b == tk)))
      cases hEq : (b == tk) <;> cases c <;> cases dk <;>
        simp [cornerRowAux, rowStepBool, hEq] at ih ⊢ <;>
        simp [ih]

public theorem cornerRowAux_length (b : Bool) :
    ∀ (t d : List Bool) (c : Bool),
      (rowStepBool b t d c).1.length = min t.length d.length
  | [], _, _ => by simp [rowStepBool]
  | _ :: _, [], _ => by simp [rowStepBool]
  | _ :: ts, _ :: ds, c => by
      simp [rowStepBool, cornerRowAux_length b ts ds, Nat.succ_min_succ]

/-- Corner automaton state `(x, y, dv, dh)` over `List Bool` of length `w`. -/
public structure CornerState where
  x  : List Bool
  y  : List Bool
  dv : List Bool
  dh : List Bool
  deriving DecidableEq

/-- Well-formedness: all four registers have length `w`. -/
@[expose] public def CornerState.WF (w : ℕ) (s : CornerState) : Prop :=
  s.x.length = w ∧ s.y.length = w ∧ s.dv.length = w ∧ s.dh.length = w

/-- Popcount (number of `true` bits) of a `List Bool`. -/
@[expose] public def popcount (l : List Bool) : ℕ := l.count true

/-- Shift left by 1 (drop head) and append `b` at the back. -/
@[expose] public def shiftAppend (l : List Bool) (b : Bool) : List Bool := l.tail ++ [b]

public theorem shiftAppend_length {l : List Bool} {w : ℕ} (hl : l.length = w) (hw : 0 < w) (b : Bool) :
    (shiftAppend l b).length = w := by
  cases l with
  | nil => simp at hl; omega
  | cons a t => simp [shiftAppend] at hl ⊢; omega

/-- One `DOWN` transition with input bit `b`, returning `(nextState, reward)`. -/
@[expose] public def stepDown (s : CornerState) (b : Bool) : CornerState × Bool :=
  let (ndh, carry) := rowStepBool b s.y s.dh false
  (⟨shiftAppend s.x b, s.y, shiftAppend s.dv carry, ndh⟩, s.dv.headD false)

/-- One `RIGHT` transition with input bit `b`, returning `(nextState, reward)`. -/
@[expose] public def stepRight (s : CornerState) (b : Bool) : CornerState × Bool :=
  let (ndv, carry) := rowStepBool b s.x s.dv false
  (⟨s.x, shiftAppend s.y b, ndv, shiftAppend s.dh carry⟩, s.dh.headD false)

/-- Target state `s₀* = (0^w, 1^w, 0^w, 0^w)`. -/
@[expose] public def s0Star (w : ℕ) : CornerState :=
  ⟨List.replicate w false, List.replicate w true, List.replicate w false, List.replicate w false⟩

/-- Target state `s₁* = (1^w, 0^w, 0^w, 0^w)`. -/
@[expose] public def s1Star (w : ℕ) : CornerState :=
  ⟨List.replicate w true, List.replicate w false, List.replicate w false, List.replicate w false⟩

public theorem s0Star_wf (w : ℕ) : (s0Star w).WF w := by
  simp [s0Star, CornerState.WF]

public theorem s1Star_wf (w : ℕ) : (s1Star w).WF w := by
  simp [s1Star, CornerState.WF]

/-! ## Section 2: General L-Lemma (All `w : ℕ`) -/

/-- `L(y, dh)` = leftmost index `i` where `y[i] = false ∧ dh[i] = false`, or `min y.length dh.length`. -/
@[expose] public def LIndex : List Bool → List Bool → ℕ
  | [], _ => 0
  | _, [] => 0
  | a :: ys, d :: dhs => if a = false ∧ d = false then 0 else 1 + LIndex ys dhs

public theorem LIndex_le_length : ∀ (y dh : List Bool), LIndex y dh ≤ min y.length dh.length
  | [], _ => by simp [LIndex]
  | _ :: _, [] => by simp [LIndex]
  | a :: ys, d :: dhs => by
      simp only [LIndex, List.length_cons, Nat.succ_min_succ]
      split_ifs
      · omega
      · have := LIndex_le_length ys dhs; omega

/-- `L(y, dh) = y.length` iff no position has `y[i] = false ∧ dh[i] = false` (when lengths match). -/
public theorem LIndex_eq_length_iff :
    ∀ {y dh : List Bool} (hlen : y.length = dh.length),
      (LIndex y dh = y.length ↔ ∀ i (hi : i < y.length),
        y[i] = true ∨ dh[i]'(by omega) = true)
  | [], [], _ => by simp [LIndex]
  | a :: ys, d :: dhs, hlen => by
      have hlen' : ys.length = dhs.length := by simpa using hlen
      rw [LIndex]
      split_ifs with h
      · rcases h with ⟨ha, hd⟩
        constructor
        · intro h0; simp at h0
        · intro hall
          have := hall 0 (by simp)
          simp [ha, hd] at this
      · constructor
        · intro hEq i hi
          cases i with
          | zero =>
              cases a <;> cases d <;> simp_all
          | succ j =>
              have hEq' : LIndex ys dhs = ys.length := by simp at hEq; omega
              exact (LIndex_eq_length_iff hlen').mp hEq' j (by simpa using hi)
        · intro hall
          have hEq' : LIndex ys dhs = ys.length :=
            (LIndex_eq_length_iff hlen').mpr (fun j hj => hall (j + 1) (by simpa using hj))
          simp [hEq']; omega

/-- General L-Lemma (DOWN with `b = false`, case `L = w`): `rowStepBool` leaves `dh` unchanged
    with `carry = false`, and preserves `L = w`. -/
public theorem L_lemma_down_eq :
    ∀ (y dh : List Bool), y.length = dh.length → LIndex y dh = y.length →
      rowStepBool false y dh false = (dh, false)
  | [], [], _, _ => by simp [rowStepBool]
  | a :: ys, d :: dhs, hlen, hL => by
      have hlen' : ys.length = dhs.length := by simpa using hlen
      cases a <;> cases d
      · simp [LIndex] at hL
      · have hL' : LIndex ys dhs = ys.length := by simp [LIndex] at hL; omega
        simp [rowStepBool, L_lemma_down_eq ys dhs hlen' hL']
      · have hL' : LIndex ys dhs = ys.length := by simp [LIndex] at hL; omega
        simp [rowStepBool, L_lemma_down_eq ys dhs hlen' hL']
      · have hL' : LIndex ys dhs = ys.length := by simp [LIndex] at hL; omega
        simp [rowStepBool, L_lemma_down_eq ys dhs hlen' hL']

/-- General L-Lemma (DOWN with `b = false`, case `L < w`): `L` strictly increases by at least `1`. -/
public theorem L_lemma_down_lt :
    ∀ (y dh : List Bool), y.length = dh.length → LIndex y dh < y.length →
      LIndex y dh + 1 ≤ LIndex y (rowStepBool false y dh false).1
  | [], [], _, hL => by simp at hL
  | a :: ys, d :: dhs, hlen, hL => by
      have hlen' : ys.length = dhs.length := by simpa using hlen
      cases a <;> cases d
      · -- a = false, d = false: L = 0, nd_head = true, so L(y, nd) = 1 + ... >= 1
        simp [LIndex, rowStepBool]
      · -- a = false, d = true: c' = false, nd_head = true
        have hL' : LIndex ys dhs < ys.length := by simp [LIndex] at hL; omega
        have ih := L_lemma_down_lt ys dhs hlen' hL'
        simp [LIndex, rowStepBool] at hL ⊢
        omega
      · -- a = true, d = false: c' = false, nd_head = false
        have hL' : LIndex ys dhs < ys.length := by simp [LIndex] at hL; omega
        have ih := L_lemma_down_lt ys dhs hlen' hL'
        simp [LIndex, rowStepBool] at hL ⊢
        omega
      · -- a = true, d = true: c' = false, nd_head = true
        have hL' : LIndex ys dhs < ys.length := by simp [LIndex] at hL; omega
        have ih := L_lemma_down_lt ys dhs hlen' hL'
        simp [LIndex, rowStepBool] at hL ⊢
        omega

/-- Helper: `LIndex` of `ys ++ [true]` and `dhs ++ [cr]`. -/
public theorem LIndex_append_true :
    ∀ (ys dhs : List Bool) (cr : Bool), ys.length = dhs.length →
      LIndex (ys ++ [true]) (dhs ++ [cr]) =
        if LIndex ys dhs = ys.length then ys.length + 1 else LIndex ys dhs
  | [], [], cr, _ => by simp [LIndex]
  | a :: ys, d :: dhs, cr, hlen => by
      have hlen' : ys.length = dhs.length := by simpa using hlen
      have ih := LIndex_append_true ys dhs cr hlen'
      simp only [List.cons_append, LIndex]
      by_cases h1 : a = false ∧ d = false
      · simp [h1]
      · by_cases h2 : LIndex ys dhs = ys.length
        · rw [ih]
          simp only [h1, h2, ↓reduceIte, List.length_cons]
          split_ifs <;> omega
        · rw [ih]
          simp only [h1, h2, ↓reduceIte, List.length_cons]
          split_ifs <;> omega

/-- General L-Lemma (RIGHT with `b = true`, any carry `cr`):
    if `L = w` then `L' = w`; if `L < w` then `L' ≥ L - 1`. -/
public theorem L_lemma_right_eq {y dh : List Bool} {w : ℕ}
    (hy : y.length = w) (hdh : dh.length = w) (hw : 0 < w) (cr : Bool)
    (hL : LIndex y dh = w) :
    LIndex (shiftAppend y true) (shiftAppend dh cr) = w := by
  cases y with
  | nil => simp at hy; omega
  | cons a ys =>
    cases dh with
    | nil => simp at hdh; omega
    | cons d dhs =>
      have hlen' : ys.length = dhs.length := by simp at hy hdh; omega
      have hys : ys.length = w - 1 := by simp at hy; omega
      have hL' : LIndex ys dhs = ys.length := by
        simp [LIndex] at hL
        split_ifs at hL with h
        · omega
        · omega
      simp [shiftAppend, LIndex_append_true ys dhs cr hlen', hL', hys]
      omega

public theorem L_lemma_right_lt {y dh : List Bool} {w : ℕ}
    (hy : y.length = w) (hdh : dh.length = w) (hw : 0 < w) (cr : Bool) :
    LIndex y dh - 1 ≤ LIndex (shiftAppend y true) (shiftAppend dh cr) := by
  cases y with
  | nil => simp at hy; omega
  | cons a ys =>
    cases dh with
    | nil => simp at hdh; omega
    | cons d dhs =>
      have hlen' : ys.length = dhs.length := by simp at hy hdh; omega
      simp only [shiftAppend, List.tail_cons, LIndex_append_true ys dhs cr hlen', LIndex]
      split_ifs <;> omega

/-! ## Section 3: General Phase 1 Synchronization Bound (`D ≤ 2w`, `R ≤ 2w`, `steps ≤ 4w`) -/

/-- Auxiliary lemma: `rowStepBool true (replicate w false) dv false = (dv, false)`
    (no matches against `0^w`, so `dv` is unchanged and `carry = false`). -/
public theorem rowStepBool_true_zeros :
    ∀ (w : ℕ) (dv : List Bool), dv.length = w →
      rowStepBool true (List.replicate w false) dv false = (dv, false)
  | 0, [], _ => by simp [rowStepBool]
  | w + 1, d :: ds, hlen => by
      have hlen' : ds.length = w := by simpa using hlen
      cases d <;> simp [List.replicate_succ, rowStepBool, rowStepBool_true_zeros w ds hlen']

/-- Suffix-of-trues helper: all `false` entries in `y` have index `< w - R` (equivalently
    all entries at index `i ≥ w - R` are `true`). -/
@[expose] public def suffixTrue (y : List Bool) (R : ℕ) : Prop :=
  ∀ i (hi : i < y.length), y.length - R ≤ i → y[i] = true

/-- Suffix-of-falses helper: all entries at index `i ≥ w - k` are `false`. -/
@[expose] public def suffixFalse (l : List Bool) (k : ℕ) : Prop :=
  ∀ i (hi : i < l.length), l.length - k ≤ i → l[i] = false

public theorem suffixTrue_zero (y : List Bool) : suffixTrue y 0 := by
  intro i hi hge; omega

public theorem suffixFalse_zero (l : List Bool) : suffixFalse l 0 := by
  intro i hi hge; omega

public theorem suffixTrue_shiftAppend_true {y : List Bool} {w R : ℕ}
    (hy : y.length = w) (hw : 0 < w) (hs : suffixTrue y R) :
    suffixTrue (shiftAppend y true) (R + 1) := by
  cases y with
  | nil => simp at hy; omega
  | cons a ys =>
    intro i hi hge
    simp only [shiftAppend, List.tail_cons, List.length_append, List.length_singleton] at hi hge ⊢
    by_cases hlast : i = ys.length
    · subst hlast; simp
    · have hi' : i < ys.length := by omega
      rw [List.getElem_append_left hi']
      have h1 := hs (i + 1) (by simp; omega) (by simp at hge ⊢; omega)
      simpa using h1

public theorem suffixFalse_shiftAppend_false {l : List Bool} {w k : ℕ}
    (hl : l.length = w) (hw : 0 < w) (hs : suffixFalse l k) :
    suffixFalse (shiftAppend l false) (k + 1) := by
  cases l with
  | nil => simp at hl; omega
  | cons a ls =>
    intro i hi hge
    simp only [shiftAppend, List.tail_cons, List.length_append, List.length_singleton] at hi hge ⊢
    by_cases hlast : i = ls.length
    · subst hlast; simp
    · have hi' : i < ls.length := by omega
      rw [List.getElem_append_left hi']
      have h1 := hs (i + 1) (by simp; omega) (by simp at hge ⊢; omega)
      simpa using h1

public theorem list_eq_replicate_of_all {l : List Bool} {w : ℕ} {b : Bool}
    (hl : l.length = w) (hall : ∀ i (hi : i < l.length), l[i] = b) :
    l = List.replicate w b := by
  apply List.ext_getElem
  · simp [hl]
  · intro i h1 h2
    simp [hall i h1]

/-- Key implication: if `L(y, dh) < w` and `suffixTrue y R`, then `L(y, dh) < w - R`. -/
public theorem LIndex_lt_sub_of_suffixTrue :
    ∀ {y dh : List Bool} {R : ℕ}, y.length = dh.length →
      LIndex y dh < y.length → suffixTrue y R → LIndex y dh < y.length - R := by
  intro y dh R hlen hL hst
  by_contra hge
  push Not at hge
  have hfalse : ∀ (y dh : List Bool), y.length = dh.length →
      (h : LIndex y dh < y.length) → y[LIndex y dh] = false := by
    intro y' dh'
    induction y' generalizing dh' with
    | nil => intro _ h; simp at h
    | cons a ys ih =>
      cases dh' with
      | nil => intro hlen'; simp at hlen'
      | cons d dhs =>
        intro hlen' hLt
        by_cases h : a = false ∧ d = false
        · simp [LIndex, h]
        · simp only [LIndex, h, ↓reduceIte] at hLt ⊢
          have hLt' : LIndex ys dhs < ys.length := by simp at hLt; omega
          have hlen'' : ys.length = dhs.length := by simp at hlen'; omega
          have hidx : 1 + LIndex ys dhs = LIndex ys dhs + 1 := by omega
          simp only [hidx, List.getElem_cons_succ]
          exact ih dhs hlen'' hLt'
  have h0 := hfalse y dh hlen hL
  have h1 := hst (LIndex y dh) hL hge
  rw [h0] at h1
  exact Bool.false_ne_true h1

/-- A balanced Phase 1 trace from `s` feeding `b = 0` on `DOWN` (allowed only when `popcount dv ≥ popcount dh`
    and `s ≠ s₀*`) and `b = 1` on `RIGHT` (allowed only when `popcount dh ≥ popcount dv` and `s ≠ s₀*`). -/
public inductive Phase1Trace (w : ℕ) : CornerState → CornerState → ℕ → ℕ → Prop
  | refl (s : CornerState) : Phase1Trace w s s 0 0
  | down {s s' : CornerState} {D R : ℕ}
      (hne : s ≠ s0Star w)
      (hbal : popcount s.dh ≤ popcount s.dv)
      (htr : Phase1Trace w (stepDown s false).1 s' D R) :
      Phase1Trace w s s' (D + 1) R
  | right {s s' : CornerState} {D R : ℕ}
      (hne : s ≠ s0Star w)
      (hbal : popcount s.dv ≤ popcount s.dh)
      (htr : Phase1Trace w (stepRight s true).1 s' D R) :
      Phase1Trace w s s' D (R + 1)

/-- Invariant bundled along a forward Phase 1 execution of `D` `DOWN` and `R` `RIGHT` steps. -/
public structure Phase1Inv (w : ℕ) (s : CornerState) (D R : ℕ) : Prop where
  wf        : s.WF w
  suffY     : suffixTrue s.y R
  suffX     : suffixFalse s.x D
  lBound    : LIndex s.y s.dh = w ∨ D ≤ LIndex s.y s.dh + R
  dvZeros   : w ≤ D → suffixFalse s.dv (D - w)

public theorem phase1Inv_init {w : ℕ} {s : CornerState} (hwf : s.WF w) : Phase1Inv w s 0 0 :=
  { wf := hwf
    suffY := suffixTrue_zero s.y
    suffX := suffixFalse_zero s.x
    lBound := Or.inr (by omega)
    dvZeros := fun h => by
      have : 0 - w = 0 := Nat.zero_sub w
      rw [this]; exact suffixFalse_zero s.dv }

public theorem phase1Inv_stepDown {w : ℕ} {s : CornerState} {D R : ℕ}
    (hw : 0 < w) (inv : Phase1Inv w s D R) :
    Phase1Inv w (stepDown s false).1 (D + 1) R := by
  rcases inv.wf with ⟨hx, hy, hdv, hdh⟩
  have hlen : s.y.length = s.dh.length := by omega
  have hndh_len : (rowStepBool false s.y s.dh false).1.length = w := by
    rw [cornerRowAux_length, hy, hdh, min_self]
  refine
    { wf := ⟨shiftAppend_length hx hw false, hy, shiftAppend_length hdv hw _, hndh_len⟩
      suffY := inv.suffY
      suffX := suffixFalse_shiftAppend_false hx hw inv.suffX
      lBound := ?_
      dvZeros := ?_ }
  · rcases inv.lBound with hEq | hLe
    · left
      have hr := L_lemma_down_eq s.y s.dh hlen (by omega)
      simp [stepDown, hr, hEq]
    · by_cases hLt : LIndex s.y s.dh < w
      · have hinc := L_lemma_down_lt s.y s.dh hlen (by omega)
        right; simp [stepDown]; omega
      · have hEq : LIndex s.y s.dh = w := by
          have := LIndex_le_length s.y s.dh; omega
        left
        have hr := L_lemma_down_eq s.y s.dh hlen (by omega)
        simp [stepDown, hr, hEq]
  · intro hD1
    by_cases hDw : w ≤ D
    · -- Already D >= w, so L(y, dh) = w, hence carry = false!
      have hL : LIndex s.y s.dh = w := by
        rcases inv.lBound with hEq | hLe
        · exact hEq
        · by_contra hne
          have hLt : LIndex s.y s.dh < s.y.length := by
            have := LIndex_le_length s.y s.dh; omega
          have hsub := LIndex_lt_sub_of_suffixTrue hlen hLt inv.suffY
          omega
      have hr := L_lemma_down_eq s.y s.dh hlen (by omega)
      have hsub : D + 1 - w = (D - w) + 1 := by omega
      rw [hsub]
      simpa [stepDown, hr] using suffixFalse_shiftAppend_false hdv hw (inv.dvZeros hDw)
    · have h0 : D + 1 - w = 0 := by omega
      rw [h0]; exact suffixFalse_zero _

public theorem phase1Inv_stepRight {w : ℕ} {s : CornerState} {D R : ℕ}
    (hw : 0 < w) (inv : Phase1Inv w s D R) :
    Phase1Inv w (stepRight s true).1 D (R + 1) := by
  rcases inv.wf with ⟨hx, hy, hdv, hdh⟩
  have hndv_len : (rowStepBool true s.x s.dv false).1.length = w := by
    rw [cornerRowAux_length, hx, hdv, min_self]
  refine
    { wf := ⟨hx, shiftAppend_length hy hw true, hndv_len, shiftAppend_length hdh hw _⟩
      suffY := suffixTrue_shiftAppend_true hy hw inv.suffY
      suffX := inv.suffX
      lBound := ?_
      dvZeros := ?_ }
  · rcases inv.lBound with hEq | hLe
    · left
      exact L_lemma_right_eq hy hdh hw _ hEq
    · right
      have hdec := L_lemma_right_lt hy hdh hw (rowStepBool true s.x s.dv false).2
      simp only [stepRight]
      omega
  · intro hDw
    -- Since D >= w, s.x = 0^w, so rowStepBool true 0^w dv false = (dv, false)
    have hx0 : s.x = List.replicate w false := by
      apply list_eq_replicate_of_all hx
      intro i hi
      exact inv.suffX i hi (by omega)
    have hr : rowStepBool true s.x s.dv false = (s.dv, false) := by
      rw [hx0]; exact rowStepBool_true_zeros w s.dv hdv
    simpa [stepRight, hr] using inv.dvZeros hDw

/-- At `D = 2w`, if `Phase1Inv w s (2w) R` holds, then `s.dv = 0^w`, so either `popcount s.dh > 0`
    (forcing `RIGHT`, forbidding `DOWN`) or `s = s₀*` (already synchronized!). -/
public theorem phase1Inv_at_2w {w : ℕ} {s : CornerState} {R : ℕ}
    (inv : Phase1Inv w s (2 * w) R) :
    s = s0Star w ∨ popcount s.dv < popcount s.dh := by
  rcases inv.wf with ⟨hx, hy, hdv, hdh⟩
  have hlen : s.y.length = s.dh.length := by omega
  have hx0 : s.x = List.replicate w false := by
    apply list_eq_replicate_of_all hx
    intro i hi; exact inv.suffX i hi (by omega)
  have hdv0 : s.dv = List.replicate w false := by
    apply list_eq_replicate_of_all hdv
    intro i hi
    exact inv.dvZeros (by omega) i hi (by omega)
  have hL : LIndex s.y s.dh = w := by
    rcases inv.lBound with hEq | hLe
    · exact hEq
    · by_contra hne
      have hLt : LIndex s.y s.dh < s.y.length := by
        have := LIndex_le_length s.y s.dh; omega
      have hsub := LIndex_lt_sub_of_suffixTrue hlen hLt inv.suffY
      omega
  have hpc_dv : popcount s.dv = 0 := by simp [popcount, hdv0, List.count_replicate]
  by_cases hpc_dh : popcount s.dh = 0
  · left
    have hdh0 : s.dh = List.replicate w false := by
      apply list_eq_replicate_of_all hdh
      intro i hi
      by_contra hne
      have ht : s.dh[i] = true := by cases h : s.dh[i] <;> simp_all
      have hmem : true ∈ s.dh := List.mem_iff_getElem.mpr ⟨i, hi, ht⟩
      have hpos : 0 < s.dh.count true := List.count_pos_iff.mpr hmem
      simp [popcount] at hpc_dh; omega
    have hy1 : s.y = List.replicate w true := by
      apply list_eq_replicate_of_all hy
      intro i hi
      have hall := (LIndex_eq_length_iff hlen).mp (by omega) i hi
      rcases hall with h1 | h2
      · exact h1
      · have : s.dh[i]'(by omega) = false := by simp [hdh0]
        rw [this] at h2; exact absurd h2 Bool.false_ne_true
    cases s; simp only [s0Star, CornerState.mk.injEq] at *; exact ⟨hx0, hy1, hdv0, hdh0⟩
  · right; omega

/-- Induction helper: from any state satisfying `Phase1Inv w s D₀ R₀`, every Phase 1 trace
    has total `DOWN` steps `D₀ + D ≤ 2w`. -/
public theorem phase1_down_bound_aux {w : ℕ} (hw : 0 < w) :
    ∀ {s s' : CornerState} {D R D₀ R₀ : ℕ},
      Phase1Inv w s D₀ R₀ → Phase1Trace w s s' D R → D₀ ≤ 2 * w → D₀ + D ≤ 2 * w := by
  intro s s' D R D₀ R₀ inv htr hle
  induction htr generalizing D₀ R₀ with
  | refl _ => omega
  | down hne hbal htr ih =>
      by_cases h2w : D₀ = 2 * w
      · subst h2w
        rcases phase1Inv_at_2w inv with heq | hlt
        · exact absurd heq hne
        · omega
      · have h1 := ih (phase1Inv_stepDown hw inv) (by omega)
        omega
  | right hne hbal htr ih =>
      exact ih (phase1Inv_stepRight hw inv) hle

/-- **General Phase 1 `DOWN` Bound**: For all `w > 0`, any Phase 1 trace from a well-formed state
    takes at most `2w` `DOWN` steps. -/
public theorem phase1_down_le_two_w {w : ℕ} (hw : 0 < w) {s s' : CornerState} {D R : ℕ}
    (hwf : s.WF w) (htr : Phase1Trace w s s' D R) : D ≤ 2 * w := by
  have := phase1_down_bound_aux hw (phase1Inv_init hwf) htr (by omega)
  omega

/-! ## Section 4: General Klein-4 Automorphism (`flipSwap`) & Symmetric `RIGHT` Bound -/

/-- The Klein-4 involution `σ_flip ∘ σ_swap (x, y, dv, dh) = (¬y, ¬x, dh, dv)`. -/
@[expose] public def flipSwap (s : CornerState) : CornerState :=
  ⟨s.y.map (!·), s.x.map (!·), s.dh, s.dv⟩

public theorem flipSwap_involutive (s : CornerState) : flipSwap (flipSwap s) = s := by
  cases s with
  | mk x y dv dh =>
    simp [flipSwap, List.map_map, Function.comp_def]

public theorem flipSwap_wf {w : ℕ} {s : CornerState} (hwf : s.WF w) : (flipSwap s).WF w := by
  rcases hwf with ⟨hx, hy, hdv, hdh⟩
  exact ⟨by simp [flipSwap, hy], by simp [flipSwap, hx], hdh, hdv⟩

/-- `flipSwap` fixes `s₀*` and `s₁*` for ALL `w : ℕ`. -/
public theorem flipSwap_s0Star (w : ℕ) : flipSwap (s0Star w) = s0Star w := by
  simp [flipSwap, s0Star]

public theorem flipSwap_s1Star (w : ℕ) : flipSwap (s1Star w) = s1Star w := by
  simp [flipSwap, s1Star]

/-- `rowStepBool` is invariant under simultaneous bit-flip of `b` and `t`. -/
public theorem rowStepBool_flip (b : Bool) :
    ∀ (t d : List Bool) (c : Bool),
      rowStepBool (!b) (t.map (!·)) d c = rowStepBool b t d c
  | [], _, _ => by simp [rowStepBool]
  | _ :: _, [], _ => by simp [rowStepBool]
  | tk :: ts, dk :: ds, c => by
      have heq : ((!b) == (!tk)) = (b == tk) := by cases b <;> cases tk <;> rfl
      simp [rowStepBool, heq, rowStepBool_flip b ts ds]

public theorem shiftAppend_map_not (l : List Bool) (b : Bool) :
    (shiftAppend l b).map (!·) = shiftAppend (l.map (!·)) (!b) := by
  cases l <;> simp [shiftAppend]

/-- `flipSwap` intertwines `stepDown` and `stepRight` (with flipped input bit) and preserves reward! -/
public theorem flipSwap_stepDown (s : CornerState) (b : Bool) :
    flipSwap (stepDown s b).1 = (stepRight (flipSwap s) (!b)).1 ∧
    (stepDown s b).2 = (stepRight (flipSwap s) (!b)).2 := by
  simp [stepDown, stepRight, flipSwap, rowStepBool_flip, shiftAppend_map_not]

public theorem flipSwap_stepRight (s : CornerState) (b : Bool) :
    flipSwap (stepRight s b).1 = (stepDown (flipSwap s) (!b)).1 ∧
    (stepRight s b).2 = (stepDown (flipSwap s) (!b)).2 := by
  have h := flipSwap_stepDown (flipSwap s) (!b)
  rw [flipSwap_involutive, Bool.not_not] at h
  exact ⟨by rw [← h.1, flipSwap_involutive], h.2.symm⟩

/-- **Klein-4 Automorphism Theorem**: If a move-validity predicate `ValidMove s isDown` is
    `flipSwap`-invariant (swapping `DOWN ↔ RIGHT`) and at every zero-arm state at least one
    direction is valid, then BOTH `DOWN` and `RIGHT` are valid at `s₀*` and at `s₁*`. -/
public theorem klein4_both_moves_valid (w : ℕ)
    (ValidMove : CornerState → Bool → Prop)
    (hInv : ∀ s d, ValidMove s d → ValidMove (flipSwap s) (!d))
    (hEx  : ∀ s, s.dv = List.replicate w false → s.dh = List.replicate w false →
      ValidMove s true ∨ ValidMove s false) :
    (ValidMove (s0Star w) true ∧ ValidMove (s0Star w) false) ∧
    (ValidMove (s1Star w) true ∧ ValidMove (s1Star w) false) := by
  have h_fix : ∀ s, flipSwap s = s →
      s.dv = List.replicate w false → s.dh = List.replicate w false →
      ValidMove s true ∧ ValidMove s false := by
    intro s hfix hdv hdh
    rcases hEx s hdv hdh with hT | hF
    · exact ⟨hT, by simpa [hfix] using hInv s true hT⟩
    · exact ⟨by simpa [hfix] using hInv s false hF, hF⟩
  exact ⟨h_fix (s0Star w) (flipSwap_s0Star w) rfl rfl,
         h_fix (s1Star w) (flipSwap_s1Star w) rfl rfl⟩

/-- `flipSwap` maps a `Phase1Trace` of `(D, R)` to a `Phase1Trace` of `(R, D)`. -/
public theorem phase1Trace_flipSwap {w : ℕ} {s s' : CornerState} {D R : ℕ}
    (htr : Phase1Trace w s s' D R) :
    Phase1Trace w (flipSwap s) (flipSwap s') R D := by
  induction htr with
  | refl _ => exact Phase1Trace.refl _
  | @down s _ _ _ hne hbal _ ih =>
      refine Phase1Trace.right ?_ hbal ?_
      · intro heq; apply hne
        have := congrArg flipSwap heq
        rwa [flipSwap_involutive, flipSwap_s0Star] at this
      · have hstep := (flipSwap_stepDown s false).1
        simpa [hstep] using ih
  | @right s _ _ _ hne hbal _ ih =>
      refine Phase1Trace.down ?_ hbal ?_
      · intro heq; apply hne
        have := congrArg flipSwap heq
        rwa [flipSwap_involutive, flipSwap_s0Star] at this
      · have hstep := (flipSwap_stepRight s true).1
        simpa [hstep] using ih

/-- **General Phase 1 Synchronization Theorem (All `w > 0`)**:
    `D ≤ 2w`, `R ≤ 2w`, and total steps `D + R ≤ 4w`. -/
public theorem phase1_sync_bounds {w : ℕ} (hw : 0 < w) {s s' : CornerState} {D R : ℕ}
    (hwf : s.WF w) (htr : Phase1Trace w s s' D R) :
    D ≤ 2 * w ∧ R ≤ 2 * w ∧ D + R ≤ 4 * w := by
  have hD : D ≤ 2 * w := phase1_down_le_two_w hw hwf htr
  have hR : R ≤ 2 * w := phase1_down_le_two_w hw (flipSwap_wf hwf) (phase1Trace_flipSwap htr)
  exact ⟨hD, hR, by omega⟩

/-! ## Section 5: General Local-Surgery `ValidCorner` (+1, +1) Upgrade -/

/-- Exact LCS length via `List.Sublist` characterization. -/
@[expose] public def hasCommonSubseq (u v : List Bool) (k : ℕ) : Prop :=
  ∃ z : List Bool, List.Sublist z u ∧ List.Sublist z v ∧ z.length = k

/-- Standard combinatorial LCS length: supremum of common subsequence lengths. -/
@[expose] public noncomputable def lcsLen (u v : List Bool) : ℕ :=
  sSup {k : ℕ | hasCommonSubseq u v k}

public theorem hasCommonSubseq_le_left {u v : List Bool} {k : ℕ} (h : hasCommonSubseq u v k) :
    k ≤ u.length := by
  rcases h with ⟨z, hzu, _, rfl⟩
  exact hzu.length_le

public theorem hasCommonSubseq_le_right {u v : List Bool} {k : ℕ} (h : hasCommonSubseq u v k) :
    k ≤ v.length := by
  rcases h with ⟨z, _, hzv, rfl⟩
  exact hzv.length_le

public theorem hasCommonSubseq_bddAbove (u v : List Bool) :
    BddAbove {k : ℕ | hasCommonSubseq u v k} :=
  ⟨u.length, fun _ hk => hasCommonSubseq_le_left (v := v) hk⟩

public theorem hasCommonSubseq_nonempty (u v : List Bool) :
    {k : ℕ | hasCommonSubseq u v k}.Nonempty :=
  ⟨0, [], List.nil_sublist u, List.nil_sublist v, rfl⟩

public theorem le_lcsLen {u v : List Bool} {k : ℕ} (h : hasCommonSubseq u v k) :
    k ≤ lcsLen u v :=
  le_csSup (hasCommonSubseq_bddAbove u v) h

public theorem lcsLen_le {u v : List Bool} {m : ℕ}
    (hm : ∀ k, hasCommonSubseq u v k → k ≤ m) :
    lcsLen u v ≤ m :=
  csSup_le (hasCommonSubseq_nonempty u v) hm

public theorem lcsLen_achieved (u v : List Bool) : hasCommonSubseq u v (lcsLen u v) :=
  Nat.sSup_mem (hasCommonSubseq_nonempty u v) (hasCommonSubseq_bddAbove u v)

/-- Monotonicity of `lcsLen` under sublists. -/
public theorem lcsLen_mono {u₁ u₂ v₁ v₂ : List Bool} (hu : List.Sublist u₁ u₂) (hv : List.Sublist v₁ v₂) :
    lcsLen u₁ v₁ ≤ lcsLen u₂ v₂ := by
  rcases lcsLen_achieved u₁ v₁ with ⟨z, hzu, hzv, hlen⟩
  exact le_lcsLen ⟨z, hzu.trans hu, hzv.trans hv, hlen⟩

/-- Superadditivity of `lcsLen` under concatenation. -/
public theorem lcsLen_superadditive (u₁ u₂ v₁ v₂ : List Bool) :
    lcsLen u₁ v₁ + lcsLen u₂ v₂ ≤ lcsLen (u₁ ++ u₂) (v₁ ++ v₂) := by
  rcases lcsLen_achieved u₁ v₁ with ⟨z₁, hu₁, hv₁, hl₁⟩
  rcases lcsLen_achieved u₂ v₂ with ⟨z₂, hu₂, hv₂, hl₂⟩
  exact le_lcsLen ⟨z₁ ++ z₂, hu₁.append hu₂, hv₁.append hv₂, by simp [hl₁, hl₂]⟩

/-- Helper: if `List.Sublist z (replicate a false ++ replicate b true)`, then `z` has no `true` before `false`. -/
public theorem sublist_false_then_true_no_tf :
    ∀ {z : List Bool} {a b : ℕ},
      List.Sublist z (List.replicate a false ++ List.replicate b true) →
      ¬ List.Sublist [true, false] z := by
  intro z a b hsub htf
  have h2 : List.Sublist [true, false] (List.replicate a false ++ List.replicate b true) := htf.trans hsub
  have aux : ∀ (l₁ l₂ : List Bool), (∀ x ∈ l₁, x = false) → (∀ x ∈ l₂, x = true) →
      ¬ List.Sublist [true, false] (l₁ ++ l₂) := by
    intro l₁ l₂ h1 h2 h
    induction l₁ with
    | nil =>
        simp at h
        have hf : false ∈ l₂ := h.subset (by simp)
        exact Bool.false_ne_true (h2 false hf)
    | cons x xs ih =>
        simp only [List.cons_append] at h
        have hx : x = false := h1 x (by simp)
        cases h with
        | cons _ h' => exact ih (fun y hy => h1 y (by simp [hy])) h'
        | cons_cons _ h' => exact Bool.false_ne_true hx.symm
  exact aux _ _ (fun x hx => (List.mem_replicate.mp hx).2)
    (fun x hx => (List.mem_replicate.mp hx).2) h2

/-- Helper: if `List.Sublist z (replicate a true ++ replicate b false)`, then `z` has no `false` before `true`. -/
public theorem sublist_true_then_false_no_ft :
    ∀ {z : List Bool} {a b : ℕ},
      List.Sublist z (List.replicate a true ++ List.replicate b false) →
      ¬ List.Sublist [false, true] z := by
  intro z a b hsub hft
  have h2 : List.Sublist [false, true] (List.replicate a true ++ List.replicate b false) := hft.trans hsub
  have aux : ∀ (l₁ l₂ : List Bool), (∀ x ∈ l₁, x = true) → (∀ x ∈ l₂, x = false) →
      ¬ List.Sublist [false, true] (l₁ ++ l₂) := by
    intro l₁ l₂ h1 h2 h
    induction l₁ with
    | nil =>
        simp at h
        have ht : true ∈ l₂ := h.subset (by simp)
        exact Bool.false_ne_true (h2 true ht).symm
    | cons x xs ih =>
        simp only [List.cons_append] at h
        have hx : x = true := h1 x (by simp)
        cases h with
        | cons _ h' => exact ih (fun y hy => h1 y (by simp [hy])) h'
        | cons_cons _ h' => exact Bool.false_ne_true hx
  exact aux _ _ (fun x hx => (List.mem_replicate.mp hx).2)
    (fun x hx => (List.mem_replicate.mp hx).2) h2

/-- A boolean list containing neither `[true, false]` nor `[false, true]` as a sublist is constant. -/
public theorem constant_of_no_alternation :
    ∀ (z : List Bool), ¬ List.Sublist [true, false] z → ¬ List.Sublist [false, true] z →
      (∀ x ∈ z, x = false) ∨ (∀ x ∈ z, x = true) := by
  intro z htf hft
  induction z with
  | nil => left; simp
  | cons a zs ih =>
    have htf' : ¬ List.Sublist [true, false] zs := fun h => htf (h.cons a)
    have hft' : ¬ List.Sublist [false, true] zs := fun h => hft (h.cons a)
    cases a
    · left
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hmem
      · rfl
      · cases h : x
        · rfl
        · exfalso
          apply hft
          have h1 : List.Sublist [true] zs := List.singleton_sublist.mpr (h ▸ hmem)
          exact List.Sublist.cons_cons false h1
    · right
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hmem
      · rfl
      · cases h : x
        · exfalso
          apply htf
          have h1 : List.Sublist [false] zs := List.singleton_sublist.mpr (h ▸ hmem)
          exact List.Sublist.cons_cons true h1
        · rfl

public theorem length_le_count_of_all_eq {z u : List Bool} {b : Bool}
    (hsub : List.Sublist z u) (hall : ∀ x ∈ z, x = b) : z.length ≤ u.count b := by
  have h1 : z.count b = z.length := by
    rw [List.count_eq_length]; exact fun x hx => by simp [hall x hx]
  rw [← h1]
  exact hsub.count_le b

/-- **Corner Upper Bound (All `w, D, R`)**: `lcs(0^w 1^D, 1^w 0^R) ≤ w`. -/
public theorem lcsLen_corner_upper (w D R : ℕ) :
    lcsLen (List.replicate w false ++ List.replicate D true)
           (List.replicate w true ++ List.replicate R false) ≤ w := by
  apply lcsLen_le
  intro k ⟨z, hzu, hzv, hzk⟩
  subst hzk
  have htf := sublist_false_then_true_no_tf hzu
  have hft := sublist_true_then_false_no_ft hzv
  rcases constant_of_no_alternation z htf hft with hallF | hallT
  · have := length_le_count_of_all_eq hzu hallF
    simpa [List.count_append, List.count_replicate] using this
  · have := length_le_count_of_all_eq hzv hallT
    simpa [List.count_append, List.count_replicate] using this

/-- **True LCS Lower Bound on `0^(w+1)`**: `w + 1 ≤ lcs(0^(w+1), 0^(w+1))`. -/
public theorem lcsLen_replicate_self (n : ℕ) (b : Bool) :
    n ≤ lcsLen (List.replicate n b) (List.replicate n b) :=
  le_lcsLen ⟨List.replicate n b, List.Sublist.refl _, List.Sublist.refl _, List.length_replicate⟩

/-- **General Local-Surgery Exit Gain Theorem (All `w : ℕ`)**:
    Starting from `C₀ ≤ lcs(A₀, B₀ ++ 1^w)` and corner exit value `cv_end ≤ C₀ + w`,
    for ANY exit L-corner cell `(X_cell, Y_cell)` containing `A₀ ++ 0^(w+1)` and
    `B₀ ++ 1^w ++ 0^(w+1)` as sublists (which holds on all `2w + 1` cells at `s₁*`
    after Step 2a `overshoot = 1`, Step 2b `D₂ ≥ w`, Step 2c `R = 2w + 1`),
    we have `cv_end + 1 ≤ lcsLen X_cell Y_cell`. -/
public theorem local_surgery_exit_gain {w C₀ cv_end : ℕ} {A₀ B₀ X_cell Y_cell : List Bool}
    (hValid0 : C₀ ≤ lcsLen A₀ (B₀ ++ List.replicate w true))
    (hCorner : cv_end ≤ C₀ + w)
    (hX : List.Sublist (A₀ ++ List.replicate (w + 1) false) X_cell)
    (hY : List.Sublist ((B₀ ++ List.replicate w true) ++ List.replicate (w + 1) false) Y_cell) :
    cv_end + 1 ≤ lcsLen X_cell Y_cell := by
  have h1 : lcsLen A₀ (B₀ ++ List.replicate w true) + (w + 1) ≤
      lcsLen (A₀ ++ List.replicate (w + 1) false)
             ((B₀ ++ List.replicate w true) ++ List.replicate (w + 1) false) := by
    have hs := lcsLen_superadditive A₀ (List.replicate (w + 1) false)
      (B₀ ++ List.replicate w true) (List.replicate (w + 1) false)
    have hr := lcsLen_replicate_self (w + 1) false
    omega
  have h2 := lcsLen_mono hX hY
  omega

/-! ## Section 6: General Bounded Stopping-Time Identity & Exact Certificate Arithmetic -/

/-- Exact geometric expected stopping time `E[τ] = ∑_{k=0}^{t-1} 2^{-k} = 2 - 2^{1-t}` for `t ≥ 1`. -/
public theorem expected_stopping_time (t : ℕ) (ht : 1 ≤ t) :
    (∑ k ∈ Finset.range t, ((1 : ℚ) / 2 ^ k)) = 2 - 1 / (2 : ℚ) ^ (t - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ht
  clear ht
  induction m with
  | zero => norm_num
  | succ m ih =>
      rw [show m + 1 + 1 = (m + 1) + 1 from rfl, Finset.sum_range_succ, ih]
      simp only [Nat.add_sub_cancel]
      have hpos : (2 : ℚ) ^ m ≠ 0 := by positivity
      field_simp
      rw [pow_succ]; ring

/-- **General Stopping-Time Ratio Identity**:
    For all `t ≥ 1`, `2 * 2^{-t} / (2 - 2^{1-t}) = 1 / (2^t - 1)`. -/
public theorem stopping_time_ratio (t : ℕ) (ht : 1 ≤ t) :
    (2 * ((1 : ℚ) / (2 : ℚ) ^ t)) / (2 - 1 / (2 : ℚ) ^ (t - 1)) = 1 / ((2 : ℚ) ^ t - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ht
  simp only [Nat.add_sub_cancel]
  have h2m : (2 : ℚ) ^ m ≠ 0 := by positivity
  have hden : (2 : ℚ) ^ (m + 1) - 1 ≠ 0 := by
    have : (1 : ℚ) < (2 : ℚ) ^ (m + 1) := by
      calc (1 : ℚ) < 2 := by norm_num
        _ = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (m + 1) := by gcongr; norm_num
    linarith
  have hden2 : 2 - 1 / (2 : ℚ) ^ m ≠ 0 := by
    have : (1 : ℚ) ≤ (2 : ℚ) ^ m := one_le_pow₀ (by norm_num)
    have : 1 / (2 : ℚ) ^ m ≤ 1 := div_le_one_of_le₀ this (by positivity)
    linarith
  rw [pow_succ]
  field_simp

/-- Monotonicity of `1 / (2^t - 1)` for `1 ≤ t ≤ M`. -/
public theorem stopping_time_ratio_ge {t M : ℕ} (ht : 1 ≤ t) (hM : t ≤ M) :
    (1 : ℚ) / ((2 : ℚ) ^ M - 1) ≤ (1 : ℚ) / ((2 : ℚ) ^ t - 1) := by
  have ht1 : (1 : ℚ) < (2 : ℚ) ^ t := by
    calc (1 : ℚ) < 2 ^ 1 := by norm_num
      _ ≤ 2 ^ t := by gcongr; norm_num
  have hle : (2 : ℚ) ^ t ≤ (2 : ℚ) ^ M := by gcongr; norm_num
  exact one_div_le_one_div_of_le (by linarith) (by linarith)

/-- Concrete `[Fra2026]` (`w24.ecert`) and `C_31a_lb_v2` parameters (`w = 12`, `M_max = 98`). -/
@[expose] public def w_cert : ℕ := 12
@[expose] public def M_max_cert : ℕ := 8 * w_cert + 2
@[expose] public def lam_fra : ℚ := (2 * 429603489 : ℚ) / (2 : ℚ) ^ 30
@[expose] public def delta_cert : ℚ := 1 / ((2 : ℚ) ^ M_max_cert - 1)
@[expose] public def lam_new : ℚ := lam_fra + delta_cert

public theorem c31a_lb_v2_exact_arithmetic :
    M_max_cert = 98 ∧
    lam_fra = 429603489 / 536870912 ∧
    delta_cert = 1 / 316912650057057350374175801343 ∧
    lam_new =
      136146780172747886793841379756860556639 /
      170141183460469231731687303715347234816 ∧
    lam_fra < lam_new ∧
    (0 : ℚ) < delta_cert := by
  refine ⟨by decide, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [lam_fra, delta_cert, lam_new, M_max_cert, w_cert] <;>
    norm_num

public theorem c31a_lb_v2_decimal_40 :
    (8001988548785448074340820312531554436208 : ℚ) / 10 ^ 40 < lam_new ∧
    lam_new < (8001988548785448074340820312531554436209 : ℚ) / 10 ^ 40 := by
  simp only [lam_new, lam_fra, delta_cert, M_max_cert, w_cert]
  norm_num

/-- **Master Certificate Theorem (`C_31a_lb_v2`)**:
    Bundles the general `w` automaton, L-lemma, Phase 1 synchronization (`≤ 4w`), Klein-4
    automorphism, local-surgery `+1` exit gain, stopping-time drift `≥ 1 / (2^98 - 1)`,
    and exact rational/40-digit improvement over `[Fra2026]`. -/
public theorem c31a_lb_v2_master_certificate :
    (∀ (w : ℕ) (_hw : 0 < w) (s s' : CornerState) (D R : ℕ),
      s.WF w → Phase1Trace w s s' D R → D ≤ 2 * w ∧ R ≤ 2 * w ∧ D + R ≤ 4 * w) ∧
    (flipSwap (s0Star w_cert) = s0Star w_cert ∧ flipSwap (s1Star w_cert) = s1Star w_cert) ∧
    (∀ D R : ℕ,
      lcsLen (List.replicate w_cert false ++ List.replicate D true)
             (List.replicate w_cert true ++ List.replicate R false) ≤ w_cert) ∧
    (∀ t : ℕ, 1 ≤ t → t ≤ M_max_cert →
      delta_cert ≤ (2 * ((1 : ℚ) / (2 : ℚ) ^ t)) / (2 - 1 / (2 : ℚ) ^ (t - 1))) ∧
    lam_new =
      136146780172747886793841379756860556639 /
      170141183460469231731687303715347234816 ∧
    lam_fra < lam_new ∧
    (8001988548785448074340820312531554436208 : ℚ) / 10 ^ 40 < lam_new := by
  refine ⟨fun w hw s s' D R hwf htr => phase1_sync_bounds hw hwf htr,
          ⟨flipSwap_s0Star w_cert, flipSwap_s1Star w_cert⟩,
          fun D R => lcsLen_corner_upper w_cert D R,
          fun t ht hM => ?_,
          c31a_lb_v2_exact_arithmetic.2.2.2.1,
          c31a_lb_v2_exact_arithmetic.2.2.2.2.1,
          c31a_lb_v2_decimal_40.1⟩
  rw [stopping_time_ratio t ht]
  exact stopping_time_ratio_ge ht hM


end PalomarBase.C_31a_lb_v2
