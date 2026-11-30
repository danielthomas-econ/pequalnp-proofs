import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_100107__k8
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

def fn0 (x : Fin 7 → Bool) : Bool := (340256303628147473499625903431452983296 : ℕ).testBit (tableIndex x)
def fn1 (x : Fin 6 → Bool) : Bool := (18216198477879214080 : ℕ).testBit (tableIndex x)
def fn2 (x : Fin 5 → Bool) : Bool := (3938492544 : ℕ).testBit (tableIndex x)
def fn3 (x : Fin 4 → Bool) : Bool := (60552 : ℕ).testBit (tableIndex x)

def rowVec (n r : Nat) : Fin n → Bool :=
  fun j => r.testBit j.val

def insertBit {n : Nat} (i : Fin (n + 1)) (b : Bool) (x : Fin n → Bool) : Fin (n + 1) → Bool :=
  fun j =>
    if h1 : j.val < i.val then x ⟨j.val, by omega⟩
    else if h2 : j.val = i.val then b
    else x ⟨j.val - 1, by omega⟩

inductive SVal where
  | c (b : Bool)
  | w (idx : Nat)

def SVal.eval (ws : List Bool) : SVal → Bool
  | SVal.c b => b
  | SVal.w idx => ws.getD idx false

def svGet (mp : List SVal) (k : Nat) : SVal :=
  mp.getD k (SVal.c false)

def initMap (n : Nat) (i : Fin (n + 1)) (b : Bool) : List SVal :=
  List.ofFn fun j : Fin (n + 1) =>
    if j.val < i.val then SVal.w j.val
    else if j.val = i.val then SVal.c b
    else SVal.w (j.val - 1)

def stepAnd2 (a1 a2 : SVal) (nextW : Nat) : SVal × Option Gate :=
  match a1, a2 with
  | SVal.c false, _ => (SVal.c false, none)
  | _, SVal.c false => (SVal.c false, none)
  | SVal.c true, v => (v, none)
  | v, SVal.c true => (v, none)
  | SVal.w i1, SVal.w i2 => (SVal.w nextW, some ⟨GateOp.and, [i1, i2]⟩)

def stepOr2 (a1 a2 : SVal) (nextW : Nat) : SVal × Option Gate :=
  match a1, a2 with
  | SVal.c true, _ => (SVal.c true, none)
  | _, SVal.c true => (SVal.c true, none)
  | SVal.c false, v => (v, none)
  | v, SVal.c false => (v, none)
  | SVal.w i1, SVal.w i2 => (SVal.w nextW, some ⟨GateOp.or, [i1, i2]⟩)

def stepNot1 (a1 : SVal) (nextW : Nat) : SVal × Option Gate :=
  match a1 with
  | SVal.c v => (SVal.c (!v), none)
  | SVal.w i1 => (SVal.w nextW, some ⟨GateOp.not, [i1]⟩)

def stepGate (g : Gate) (mp : List SVal) (nextW : Nat) : SVal × Option Gate :=
  match g.op, g.inputs with
  | GateOp.and, [] => (SVal.c true, none)
  | GateOp.and, [k1] => (svGet mp k1, none)
  | GateOp.and, [k1, k2] => stepAnd2 (svGet mp k1) (svGet mp k2) nextW
  | GateOp.or, [] => (SVal.c false, none)
  | GateOp.or, [k1] => (svGet mp k1, none)
  | GateOp.or, [k1, k2] => stepOr2 (svGet mp k1) (svGet mp k2) nextW
  | GateOp.not, [] => (SVal.c true, none)
  | GateOp.not, k1 :: _ => stepNot1 (svGet mp k1) nextW
  | _, _ => (SVal.c false, none)

def reduceGates : Nat → List Gate → List SVal → List SVal × List Gate
  | _, [], mp => (mp, [])
  | nextW, g :: gs, mp =>
    let res := stepGate g mp nextW
    match res.2 with
    | none => reduceGates nextW gs (mp ++ [res.1])
    | some g' =>
      let recRes := reduceGates (nextW + 1) gs (mp ++ [res.1])
      (recRes.1, g' :: recRes.2)

def foldWires (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

private theorem getD_append_lt {α : Type} (xs : List α) (y d : α) (k : Nat) (hk : k < xs.length) :
    (xs ++ [y]).getD k d = xs.getD k d := by
  induction xs generalizing k with
  | nil => contradiction
  | cons a xs ih =>
    cases k with
    | zero => rfl
    | succ k => exact ih k (Nat.succ_lt_succ_iff.mp hk)

private theorem getD_append_eq {α : Type} (xs : List α) (y d : α) :
    (xs ++ [y]).getD xs.length d = y := by
  induction xs with
  | nil => rfl
  | cons a xs ih => exact ih

private theorem getD_append_gt {α : Type} (xs : List α) (y d : α) (k : Nat) (hk : xs.length < k) :
    (xs ++ [y]).getD k d = d := by
  induction xs generalizing k with
  | nil =>
    cases k with
    | zero => contradiction
    | succ k => rfl
  | cons a xs ih =>
    cases k with
    | zero => contradiction
    | succ k => exact ih k (Nat.succ_lt_succ_iff.mp hk)

private theorem svGet_append_lt (mp : List SVal) (sv : SVal) (k : Nat) (hk : k < mp.length) :
    svGet (mp ++ [sv]) k = svGet mp k := getD_append_lt mp sv (SVal.c false) k hk

private theorem svGet_append_eq (mp : List SVal) (sv : SVal) :
    svGet (mp ++ [sv]) mp.length = sv := getD_append_eq mp sv (SVal.c false)

private theorem svGet_append_gt (mp : List SVal) (sv : SVal) (k : Nat) (hk : mp.length < k) :
    svGet (mp ++ [sv]) k = SVal.c false := getD_append_gt mp sv (SVal.c false) k hk

private theorem eval_sval_append (ws : List Bool) (v : Bool) (sv : SVal)
    (hlt : ∀ idx, sv = SVal.w idx → idx < ws.length) :
    SVal.eval (ws ++ [v]) sv = SVal.eval ws sv := by
  cases sv with
  | c b => rfl
  | w idx => exact getD_append_lt ws v false idx (hlt idx rfl)

private theorem getD_ofFn {α : Type} {n : Nat} (f : Fin n → α) (d : α) (k : Nat) (hk : k < n) :
    (List.ofFn f).getD k d = f ⟨k, hk⟩ := by
  rw [List.getD_eq_getElem _ _ (by simpa using hk)]
  simp

private theorem getD_ofFn_ge {α : Type} {n : Nat} (f : Fin n → α) (d : α) (k : Nat) (hk : n ≤ k) :
    (List.ofFn f).getD k d = d := by
  rw [List.getD_eq_default]
  simpa using hk

private theorem stepAnd2_spec (a1 a2 : SVal) (nextW : Nat) (wSmall : List Bool)
    (h1 : ∀ idx, a1 = SVal.w idx → idx < nextW)
    (h2 : ∀ idx, a2 = SVal.w idx → idx < nextW) :
    match (stepAnd2 a1 a2 nextW).2 with
    | none => (SVal.eval wSmall a1 && SVal.eval wSmall a2) = SVal.eval wSmall (stepAnd2 a1 a2 nextW).1 ∧
              (∀ idx, (stepAnd2 a1 a2 nextW).1 = SVal.w idx → idx < nextW)
    | some g' => (stepAnd2 a1 a2 nextW).1 = SVal.w nextW ∧
                 (g'.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g'.inputs.length ≤ 2) ∧
                 (SVal.eval wSmall a1 && SVal.eval wSmall a2) = g'.op.eval (g'.inputs.map fun i => wSmall.getD i false) := by
  cases a1 with
  | c b1 =>
    cases b1 with
    | false => simp [stepAnd2, SVal.eval]
    | true =>
      cases a2 with
      | c b2 => cases b2 <;> simp [stepAnd2, SVal.eval]
      | w i2 => exact ⟨by simp [stepAnd2, SVal.eval], fun idx hx => by simp [stepAnd2] at hx; subst hx; exact h2 i2 rfl⟩
  | w i1 =>
    cases a2 with
    | c b2 =>
      cases b2 with
      | false => simp [stepAnd2, SVal.eval]
      | true => exact ⟨by simp [stepAnd2, SVal.eval], fun idx hx => by simp [stepAnd2] at hx; subst hx; exact h1 i1 rfl⟩
    | w i2 => simp [stepAnd2, SVal.eval, GateOp.eval]

private theorem stepOr2_spec (a1 a2 : SVal) (nextW : Nat) (wSmall : List Bool)
    (h1 : ∀ idx, a1 = SVal.w idx → idx < nextW)
    (h2 : ∀ idx, a2 = SVal.w idx → idx < nextW) :
    match (stepOr2 a1 a2 nextW).2 with
    | none => (SVal.eval wSmall a1 || SVal.eval wSmall a2) = SVal.eval wSmall (stepOr2 a1 a2 nextW).1 ∧
              (∀ idx, (stepOr2 a1 a2 nextW).1 = SVal.w idx → idx < nextW)
    | some g' => (stepOr2 a1 a2 nextW).1 = SVal.w nextW ∧
                 (g'.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g'.inputs.length ≤ 2) ∧
                 (SVal.eval wSmall a1 || SVal.eval wSmall a2) = g'.op.eval (g'.inputs.map fun i => wSmall.getD i false) := by
  cases a1 with
  | c b1 =>
    cases b1 with
    | true => simp [stepOr2, SVal.eval]
    | false =>
      cases a2 with
      | c b2 => cases b2 <;> simp [stepOr2, SVal.eval]
      | w i2 => exact ⟨by simp [stepOr2, SVal.eval], fun idx hx => by simp [stepOr2] at hx; subst hx; exact h2 i2 rfl⟩
  | w i1 =>
    cases a2 with
    | c b2 =>
      cases b2 with
      | true => simp [stepOr2, SVal.eval]
      | false => exact ⟨by simp [stepOr2, SVal.eval], fun idx hx => by simp [stepOr2] at hx; subst hx; exact h1 i1 rfl⟩
    | w i2 => simp [stepOr2, SVal.eval, GateOp.eval]

private theorem stepNot1_spec (a1 : SVal) (nextW : Nat) (wSmall : List Bool) :
    match (stepNot1 a1 nextW).2 with
    | none => (!(SVal.eval wSmall a1)) = SVal.eval wSmall (stepNot1 a1 nextW).1 ∧
              (∀ idx, (stepNot1 a1 nextW).1 = SVal.w idx → idx < nextW)
    | some g' => (stepNot1 a1 nextW).1 = SVal.w nextW ∧
                 (g'.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g'.inputs.length ≤ 2) ∧
                 (!(SVal.eval wSmall a1)) = g'.op.eval (g'.inputs.map fun i => wSmall.getD i false) := by
  cases a1 with
  | c b1 => simp [stepNot1, SVal.eval]
  | w i1 => simp [stepNot1, SVal.eval, GateOp.eval]

private theorem stepGate_spec (g : Gate) (mp : List SVal) (nextW : Nat) (wBig wSmall : List Bool)
    (hwS : wSmall.length = nextW)
    (hlt : ∀ sv ∈ mp, ∀ idx, sv = SVal.w idx → idx < nextW)
    (hmap : ∀ k, wBig.getD k false = SVal.eval wSmall (svGet mp k))
    (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    (match (stepGate g mp nextW).2 with
    | none =>
      g.op.eval (g.inputs.map fun i => wBig.getD i false) = SVal.eval wSmall (stepGate g mp nextW).1 ∧
      (∀ idx, (stepGate g mp nextW).1 = SVal.w idx → idx < nextW)
    | some g' =>
      (stepGate g mp nextW).1 = SVal.w nextW ∧
      (g'.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g'.inputs.length ≤ 2) ∧
      g.op.eval (g.inputs.map fun i => wBig.getD i false) = g'.op.eval (g'.inputs.map fun i => wSmall.getD i false)) := by
  have hlt_svGet : ∀ k idx, svGet mp k = SVal.w idx → idx < nextW := by
    intro k idx hk
    unfold svGet at hk
    by_cases hkl : k < mp.length
    · rw [List.getD_eq_getElem _ _ hkl] at hk
      exact hlt _ (List.getElem_mem hkl) idx hk
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hkl)] at hk
      cases hk
  rcases g with ⟨op, inputs⟩
  rcases hop with ⟨hop_mem, hin_len⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop_mem
  rcases hop_mem with rfl | rfl | rfl
  · rcases inputs with _ | ⟨k1, _ | ⟨k2, _ | ⟨k3, rest⟩⟩⟩
    · simp [stepGate, GateOp.eval, SVal.eval]
    · simp only [stepGate, GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, Bool.and_true, id_eq]
      exact ⟨hmap k1, hlt_svGet k1⟩
    · simp only [stepGate, GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, Bool.and_true, id_eq]
      rw [hmap k1, hmap k2]
      exact stepAnd2_spec (svGet mp k1) (svGet mp k2) nextW wSmall (hlt_svGet k1) (hlt_svGet k2)
    · simp at hin_len
  · rcases inputs with _ | ⟨k1, _ | ⟨k2, _ | ⟨k3, rest⟩⟩⟩
    · simp [stepGate, GateOp.eval, SVal.eval]
    · simp only [stepGate, GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, Bool.or_false, id_eq]
      exact ⟨hmap k1, hlt_svGet k1⟩
    · simp only [stepGate, GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, Bool.or_false, id_eq]
      rw [hmap k1, hmap k2]
      exact stepOr2_spec (svGet mp k1) (svGet mp k2) nextW wSmall (hlt_svGet k1) (hlt_svGet k2)
    · simp at hin_len
  · rcases inputs with _ | ⟨k1, rest⟩
    · simp [stepGate, GateOp.eval, SVal.eval]
    · change (match (stepNot1 (svGet mp k1) nextW).2 with
        | none => (!(wBig.getD k1 false)) = SVal.eval wSmall (stepNot1 (svGet mp k1) nextW).1 ∧
                  ∀ (idx : ℕ), (stepNot1 (svGet mp k1) nextW).1 = SVal.w idx → idx < nextW
        | some g' => (stepNot1 (svGet mp k1) nextW).1 = SVal.w nextW ∧
                  (g'.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g'.inputs.length ≤ 2) ∧
                  (!(wBig.getD k1 false)) = g'.op.eval (g'.inputs.map fun i => wSmall.getD i false))
      rw [hmap k1]
      exact stepNot1_spec (svGet mp k1) nextW wSmall

private theorem reduceGates_inv (gs : List Gate) (nextW : Nat) (mp : List SVal) (wBig wSmall : List Bool)
    (hwB : wBig.length = mp.length)
    (hwS : wSmall.length = nextW)
    (hlt : ∀ sv ∈ mp, ∀ idx, sv = SVal.w idx → idx < nextW)
    (hmap : ∀ k, wBig.getD k false = SVal.eval wSmall (svGet mp k))
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    let res := reduceGates nextW gs mp
    res.2.length ≤ gs.length ∧
    (∀ g' ∈ res.2, g'.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g'.inputs.length ≤ 2) ∧
    (∀ k, (foldWires gs wBig).getD k false = SVal.eval (foldWires res.2 wSmall) (svGet res.1 k)) := by
  induction gs generalizing nextW mp wBig wSmall with
  | nil =>
    exact ⟨Nat.le_refl 0, fun _ h => False.elim (List.not_mem_nil h), hmap⟩
  | cons g gs ih =>
    have hg := hfan g List.mem_cons_self
    have hgs : ∀ g0 ∈ gs, g0.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g0.inputs.length ≤ 2 :=
      fun g0 h0 => hfan g0 (List.mem_cons_of_mem _ h0)
    have hspec := stepGate_spec g mp nextW wBig wSmall hwS hlt hmap hg
    set vBig := g.op.eval (g.inputs.map fun i => wBig.getD i false)
    have hwB' : (wBig ++ [vBig]).length = (mp ++ [(stepGate g mp nextW).1]).length := by
      simp [hwB]
    simp only [reduceGates, foldWires, List.foldl_cons]
    cases hopt : (stepGate g mp nextW).2 with
    | none =>
      rw [hopt] at hspec
      have hres1 : ∀ idx, (stepGate g mp nextW).1 = SVal.w idx → idx < nextW := hspec.2
      have hlt' : ∀ sv ∈ mp ++ [(stepGate g mp nextW).1], ∀ idx, sv = SVal.w idx → idx < nextW := by
        intro sv hsv idx hidx
        rcases List.mem_append.mp hsv with h | h
        · exact hlt sv h idx hidx
        · simp only [List.mem_singleton] at h
          subst h
          exact hres1 idx hidx
      have hmap' : ∀ k, (wBig ++ [vBig]).getD k false = SVal.eval wSmall (svGet (mp ++ [(stepGate g mp nextW).1]) k) := by
        intro k
        by_cases hk1 : k < wBig.length
        · have hk1m : k < mp.length := hwB ▸ hk1
          rw [getD_append_lt wBig vBig false k hk1, svGet_append_lt mp _ k hk1m]
          exact hmap k
        · by_cases hk2 : k = wBig.length
          · subst hk2
            rw [getD_append_eq, hwB, svGet_append_eq]
            exact hspec.1
          · have hkgt : wBig.length < k := by omega
            have hkmgt : mp.length < k := hwB ▸ hkgt
            rw [getD_append_gt wBig vBig false k hkgt, svGet_append_gt mp _ k hkmgt]
            rfl
      have hrec := ih nextW (mp ++ [(stepGate g mp nextW).1]) (wBig ++ [vBig]) wSmall hwB' hwS hlt' hmap' hgs
      refine ⟨Nat.le_trans hrec.1 (Nat.le_succ _), hrec.2.1, hrec.2.2⟩
    | some g' =>
      rw [hopt] at hspec
      have hres1 : (stepGate g mp nextW).1 = SVal.w nextW := hspec.1
      have hg' : g'.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g'.inputs.length ≤ 2 := hspec.2.1
      have hev : vBig = g'.op.eval (g'.inputs.map fun i => wSmall.getD i false) := hspec.2.2
      set vSmall := g'.op.eval (g'.inputs.map fun i => wSmall.getD i false)
      have hwS' : (wSmall ++ [vSmall]).length = nextW + 1 := by simp [hwS]
      have hlt' : ∀ sv ∈ mp ++ [(stepGate g mp nextW).1], ∀ idx, sv = SVal.w idx → idx < nextW + 1 := by
        intro sv hsv idx hidx
        rcases List.mem_append.mp hsv with h | h
        · exact Nat.lt_trans (hlt sv h idx hidx) (Nat.lt_succ_self _)
        · simp only [List.mem_singleton] at h
          rw [h, hres1] at hidx
          injection hidx with heq
          omega
      have hmap' : ∀ k, (wBig ++ [vBig]).getD k false = SVal.eval (wSmall ++ [vSmall]) (svGet (mp ++ [(stepGate g mp nextW).1]) k) := by
        intro k
        by_cases hk1 : k < wBig.length
        · have hk1m : k < mp.length := hwB ▸ hk1
          rw [getD_append_lt wBig vBig false k hk1, svGet_append_lt mp _ k hk1m]
          have hsub : ∀ idx, svGet mp k = SVal.w idx → idx < wSmall.length := by
            intro idx hidx
            unfold svGet at hidx
            rw [List.getD_eq_getElem _ _ hk1m] at hidx
            exact hwS ▸ hlt _ (List.getElem_mem hk1m) idx hidx
          rw [eval_sval_append wSmall vSmall (svGet mp k) hsub]
          exact hmap k
        · by_cases hk2 : k = wBig.length
          · subst hk2
            rw [getD_append_eq, hwB, svGet_append_eq, hres1, SVal.eval, ← hwS, getD_append_eq]
            exact hev
          · have hkgt : wBig.length < k := by omega
            have hkmgt : mp.length < k := hwB ▸ hkgt
            rw [getD_append_gt wBig vBig false k hkgt, svGet_append_gt mp _ k hkmgt]
            rfl
      have hrec := ih (nextW + 1) (mp ++ [(stepGate g mp nextW).1]) (wBig ++ [vBig]) (wSmall ++ [vSmall]) hwB' hwS' hlt' hmap' hgs
      refine ⟨Nat.succ_le_succ hrec.1, ?_, ?_⟩
      · intro g0 hg0
        rcases List.mem_cons.mp hg0 with rfl | hmem
        · exact hg'
        · exact hrec.2.1 g0 hmem
      · intro k
        have hk_eq := hrec.2.2 k
        simp only [foldWires, List.foldl_cons, vBig, vSmall] at hk_eq ⊢
        exact hk_eq

private theorem stepGate_eq_indep (g : Gate) (mp : List SVal) (nextW : Nat) (w0 w1 : List Bool) (g' : Gate)
    (hsome : (stepGate g mp nextW).2 = some g')
    (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (heq : ∀ k, (∃ idx, svGet mp k = SVal.w idx) → w0.getD k false = w1.getD k false) :
    g.op.eval (g.inputs.map fun i => w0.getD i false) = g.op.eval (g.inputs.map fun i => w1.getD i false) := by
  rcases g with ⟨op, inputs⟩
  rcases hop with ⟨hop_mem, hin_len⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop_mem
  rcases hop_mem with rfl | rfl | rfl
  · rcases inputs with _ | ⟨k1, _ | ⟨k2, _ | ⟨k3, rest⟩⟩⟩
    · simp [stepGate] at hsome
    · simp [stepGate] at hsome
    · simp only [stepGate] at hsome
      cases hsv1 : svGet mp k1 with
      | c b1 =>
        cases b1 with
        | false => simp [stepAnd2, hsv1] at hsome
        | true => cases hsv2 : svGet mp k2 with
          | c b2 => cases b2 <;> simp [stepAnd2, hsv1, hsv2] at hsome
          | w i2 => simp [stepAnd2, hsv1, hsv2] at hsome
      | w i1 =>
        cases hsv2 : svGet mp k2 with
        | c b2 => cases b2 <;> simp [stepAnd2, hsv1, hsv2] at hsome
        | w i2 =>
          have e1 := heq k1 ⟨i1, hsv1⟩
          have e2 := heq k2 ⟨i2, hsv2⟩
          simp only [GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, Bool.and_true, id_eq]
          rw [e1, e2]
    · simp at hin_len
  · rcases inputs with _ | ⟨k1, _ | ⟨k2, _ | ⟨k3, rest⟩⟩⟩
    · simp [stepGate] at hsome
    · simp [stepGate] at hsome
    · simp only [stepGate] at hsome
      cases hsv1 : svGet mp k1 with
      | c b1 =>
        cases b1 with
        | true => simp [stepOr2, hsv1] at hsome
        | false => cases hsv2 : svGet mp k2 with
          | c b2 => cases b2 <;> simp [stepOr2, hsv1, hsv2] at hsome
          | w i2 => simp [stepOr2, hsv1, hsv2] at hsome
      | w i1 =>
        cases hsv2 : svGet mp k2 with
        | c b2 => cases b2 <;> simp [stepOr2, hsv1, hsv2] at hsome
        | w i2 =>
          have e1 := heq k1 ⟨i1, hsv1⟩
          have e2 := heq k2 ⟨i2, hsv2⟩
          simp only [GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, Bool.or_false, id_eq]
          rw [e1, e2]
    · simp at hin_len
  · rcases inputs with _ | ⟨k1, rest⟩
    · simp [stepGate] at hsome
    · simp only [stepGate] at hsome
      cases hsv1 : svGet mp k1 with
      | c b1 => simp [stepNot1, hsv1] at hsome
      | w i1 =>
        have e1 := heq k1 ⟨i1, hsv1⟩
        change (!(w0.getD k1 false)) = (!(w1.getD k1 false))
        rw [e1]

private theorem reduceGates_len_le (nextW : Nat) (gs : List Gate) (mp : List SVal) :
    (reduceGates nextW gs mp).2.length ≤ gs.length := by
  induction gs generalizing nextW mp with
  | nil => exact Nat.le_refl 0
  | cons g gs ih =>
    simp only [reduceGates]
    cases (stepGate g mp nextW).2 with
    | none => exact Nat.le_trans (ih _ _) (Nat.le_succ _)
    | some _ => exact Nat.succ_le_succ (ih _ _)

private theorem reduceGates_eq_len_indep (gs : List Gate) (nextW : Nat) (mp : List SVal) (w0 w1 : List Bool)
    (hlen : (reduceGates nextW gs mp).2.length = gs.length)
    (hw0 : w0.length = mp.length)
    (hw1 : w1.length = mp.length)
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (heq : ∀ k, (∃ idx, svGet mp k = SVal.w idx) → w0.getD k false = w1.getD k false) :
    (∀ k, (∃ idx, svGet (reduceGates nextW gs mp).1 k = SVal.w idx) →
      (foldWires gs w0).getD k false = (foldWires gs w1).getD k false) := by
  induction gs generalizing nextW mp w0 w1 with
  | nil => exact heq
  | cons g gs ih =>
    have hg := hfan g List.mem_cons_self
    have hgs : ∀ g0 ∈ gs, g0.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g0.inputs.length ≤ 2 :=
      fun g0 h0 => hfan g0 (List.mem_cons_of_mem _ h0)
    simp only [reduceGates] at hlen ⊢
    cases hopt : (stepGate g mp nextW).2 with
    | none =>
      exfalso
      simp only [hopt] at hlen
      have hle := reduceGates_len_le nextW gs (mp ++ [(stepGate g mp nextW).1])
      simp only [List.length_cons] at hlen
      omega
    | some g' =>
      simp only [hopt, List.length_cons, Nat.succ.injEq] at hlen
      have hv : g.op.eval (g.inputs.map fun i => w0.getD i false) =
          g.op.eval (g.inputs.map fun i => w1.getD i false) :=
        stepGate_eq_indep g mp nextW w0 w1 g' hopt hg heq
      set v0 := g.op.eval (g.inputs.map fun i => w0.getD i false)
      have hw0' : (w0 ++ [v0]).length = (mp ++ [(stepGate g mp nextW).1]).length := by simp [hw0]
      have hw1' : (w1 ++ [v0]).length = (mp ++ [(stepGate g mp nextW).1]).length := by simp [hw1]
      have heq' : ∀ k, (∃ idx, svGet (mp ++ [(stepGate g mp nextW).1]) k = SVal.w idx) →
          (w0 ++ [v0]).getD k false = (w1 ++ [v0]).getD k false := by
        intro k ⟨idx, hidx⟩
        by_cases hk1 : k < mp.length
        · have hk10 : k < w0.length := hw0 ▸ hk1
          have hk11 : k < w1.length := hw1 ▸ hk1
          rw [svGet_append_lt mp _ k hk1] at hidx
          rw [getD_append_lt w0 v0 false k hk10, getD_append_lt w1 v0 false k hk11]
          exact heq k ⟨idx, hidx⟩
        · by_cases hk2 : k = mp.length
          · subst hk2
            rw [← hw0, getD_append_eq, hw0, ← hw1, getD_append_eq]
          · have hkgt : mp.length < k := by omega
            rw [svGet_append_gt mp _ k hkgt] at hidx
            cases hidx
      have hrec := ih (nextW + 1) (mp ++ [(stepGate g mp nextW).1]) (w0 ++ [v0]) (w1 ++ [v0]) hlen hw0' hw1' hgs heq'
      intro k hk
      have hk_eq := hrec k hk
      simp only [foldWires, List.foldl_cons, v0, hv] at hk_eq ⊢
      exact hk_eq

theorem essential_drop {n : Nat} (i : Fin (n + 1)) (b : Bool)
    (f : (Fin (n + 1) → Bool) → Bool) (g : (Fin n → Bool) → Bool)
    (h_eq : ∀ x : Fin n → Bool, f (insertBit i b x) = g x)
    (x0 x1 : Fin (n + 1) → Bool)
    (h_diff : ∀ j : Fin (n + 1), j ≠ i → x0 j = x1 j)
    (h_ess : f x0 ≠ f x1)
    (y0 y1 : Fin n → Bool) (h_nc : g y0 ≠ g y1)
    (m : Nat) (h_sub : ∀ t : Nat, HasCircuitSize n g t → m ≤ t) :
    ∀ t : Nat, HasCircuitSize (n + 1) f t → m + 1 ≤ t := by
  rintro t ⟨C, hC, hsz, hev⟩
  set res := reduceGates n C.gates (initMap n i b)
  have hfan : ∀ g0 ∈ C.gates, g0.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g0.inputs.length ≤ 2 := hC
  have hinit_hlt : ∀ sv ∈ initMap n i b, ∀ idx, sv = SVal.w idx → idx < n := by
    intro sv hsv idx hidx
    simp only [initMap, List.mem_ofFn] at hsv
    rcases hsv with ⟨j, rfl⟩
    by_cases h1 : j.val < i.val <;> by_cases h2 : j.val = i.val <;> simp_all <;> omega
  have hinit_map : ∀ x : Fin n → Bool, ∀ k,
      (List.ofFn (insertBit i b x)).getD k false = SVal.eval (List.ofFn x) (svGet (initMap n i b) k) := by
    intro x k
    by_cases hk : k < n + 1
    · rw [getD_ofFn (insertBit i b x) false k hk]
      unfold svGet initMap
      rw [getD_ofFn _ (SVal.c false) k hk]
      unfold insertBit
      dsimp only
      by_cases h1 : k < i.val
      · simp only [h1, ↓reduceDIte, ↓reduceIte, SVal.eval]
        exact (getD_ofFn x false k (by omega)).symm
      · by_cases h2 : k = i.val
        · simp only [h2, Nat.lt_irrefl, ↓reduceDIte, ↓reduceIte, SVal.eval]
        · simp only [h1, ↓reduceDIte, h2, ↓reduceIte, SVal.eval]
          exact (getD_ofFn x false (k - 1) (by omega)).symm
    · have hkge : n + 1 ≤ k := Nat.le_of_not_lt hk
      rw [getD_ofFn_ge (insertBit i b x) false k hkge]
      unfold svGet
      have hkge2 : (initMap n i b).length ≤ k := by simp [initMap, hkge]
      rw [List.getD_eq_default _ _ hkge2]
      rfl
  have hinv : ∀ x : Fin n → Bool,
      res.2.length ≤ C.gates.length ∧
      (∀ g' ∈ res.2, g'.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g'.inputs.length ≤ 2) ∧
      (∀ k, (foldWires C.gates (List.ofFn (insertBit i b x))).getD k false =
        SVal.eval (foldWires res.2 (List.ofFn x)) (svGet res.1 k)) :=
    fun x => reduceGates_inv C.gates n (initMap n i b) (List.ofFn (insertBit i b x)) (List.ofFn x)
      (by simp [initMap]) (by simp) hinit_hlt (hinit_map x) hfan
  cases hsvOut : svGet res.1 C.output with
  | c bv =>
    exfalso
    have hy0 : g y0 = bv := by
      have h0 := (hinv y0).2.2 C.output
      rw [hsvOut, SVal.eval] at h0
      rw [← h_eq y0, ← hev (insertBit i b y0)]
      exact h0
    have hy1 : g y1 = bv := by
      have h1 := (hinv y1).2.2 C.output
      rw [hsvOut, SVal.eval] at h1
      rw [← h_eq y1, ← hev (insertBit i b y1)]
      exact h1
    exact h_nc (hy0.trans hy1.symm)
  | w outIdx =>
    have hlt_len : res.2.length < C.gates.length := by
      by_contra hnot
      have hle := (hinv y0).1
      have heq_len : res.2.length = C.gates.length := Nat.le_antisymm hle (Nat.le_of_not_lt hnot)
      have heq01 : ∀ k, (∃ idx, svGet (initMap n i b) k = SVal.w idx) →
          (List.ofFn x0).getD k false = (List.ofFn x1).getD k false := by
        intro k ⟨idx, hidx⟩
        by_cases hk : k < n + 1
        · rw [getD_ofFn x0 false k hk, getD_ofFn x1 false k hk]
          have hne : (⟨k, hk⟩ : Fin (n + 1)) ≠ i := by
            intro heq_fin
            have hki : k = i.val := congrArg Fin.val heq_fin
            unfold svGet initMap at hidx
            rw [getD_ofFn _ (SVal.c false) k hk] at hidx
            dsimp only at hidx
            by_cases h1 : k < i.val <;> simp_all
          exact h_diff ⟨k, hk⟩ hne
        · have hkge : n + 1 ≤ k := Nat.le_of_not_lt hk
          rw [getD_ofFn_ge x0 false k hkge, getD_ofFn_ge x1 false k hkge]
      have h_eq_out := reduceGates_eq_len_indep C.gates n (initMap n i b) (List.ofFn x0) (List.ofFn x1)
        heq_len (by simp [initMap]) (by simp [initMap]) hfan heq01 C.output ⟨outIdx, hsvOut⟩
      have hf0 : f x0 = (foldWires C.gates (List.ofFn x0)).getD C.output false := (hev x0).symm
      have hf1 : f x1 = (foldWires C.gates (List.ofFn x1)).getD C.output false := (hev x1).symm
      exact h_ess (hf0.trans (h_eq_out.trans hf1.symm))
    let C' : Circuit := ⟨res.2, outIdx⟩
    have hC' : FanInTwo C' := (hinv y0).2.1
    have hev' : ∀ x : Fin n → Bool, C'.eval (List.ofFn x) = g x := by
      intro x
      change SVal.eval (foldWires res.2 (List.ofFn x)) (SVal.w outIdx) = g x
      rw [← hsvOut, ← (hinv x).2.2 C.output, ← h_eq x]
      exact hev (insertBit i b x)
    have hm : m ≤ res.2.length := h_sub res.2.length ⟨C', hC', Nat.le_refl _, hev'⟩
    have hszC : C.gates.length ≤ t := hsz
    omega


def rows : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]

def F : List (List ℕ) := enc2 4 4 (rowFun 4 fn3) rows

def c_Kw_0 : List Nat := [
0x1002f547800c760d3207917446002df6fa416f4000000000000001a6880356a000b798f0000000000000000000050a8400084000000000026e916e290a3e100000032b52d4400001c463000001fa72b060f40000232d5c0000162248ef1d400002ff0eafedac000035a38708b71ba6e50d898331504e02816030040180703402,
0x10027c00336cec0094c0000000000000035e0030f003177d048c1400000009da810000000000000000000000000000005527e9e09a0000000263000002e40000316663359e73400000000003e800c040000000c3b4765000002fa7854d6254e264000000000321000000031b000f5778ec33af2003100026d32e6c00000002f6,
0x10000000000d10008fcae438ffd0dda00000000bb000b00000055c00ce19f4b1b52180000000000000000086e678e400000000000070800001c11a80000000ce476c695b2768a2a00000000002360025c00000001d7000c12449f2d4a6594000000039db4000000400000000000008d40000340480005a6613a03b1d059160bf,
0x12540000000b800000166831e700000002ed0000000132cbdbf0231302c5a16c0000000001bc055c91240000000bb000000004cc4c799a40000000000bac00861ce075e51e0cf1c8711c06e001d5000e200000000000000000000000000000000000001a2001272168b3741a00000000002a40030d0300000000000000000000,
0x10035c000000000000000001ff001c603b120ac000006100000001fe281720b00000000000000000000000000000000000000000004d0005b009c441e000000007700000000290001f000000000000000001310c1e917000bb8000000000168001e823c00500000000000000001fc15d71634000000000000000007f40f5c02a,
0x1d80009a9155fdd474e54002d2b46d0b3c00000000000000295a61f7000002e1cc000000000000000000008f9820025b0005600000934000b8000000000302000000000000152000000000031400930008e2d5000000001241e43000004c00028c00002d600000b5c006d9b06be2900167001ea9e800c1c00000000000000000,
0x1002e4b8ee2b84000000000000000000029327000a5d0500000d3000cfe83000000000000000000000000078906001e3da5490028e000f900000c9000676f86136400000000000000000000000008780000215000000014cbf00048c0099000003660036700000002652315962800cc4008765f000005280000219d7f63d8800,
0x1000006144bcca0fa192a0012100081d1a1f000d900000000001b09084b306952b42216000003f000d4000000000000055800000000000000000000554919b0000034800bec000028cd54000028d0000000197106804a4cd52e75870001880000000000000000000100003610000000000000000a1e43c4002096020ca2002e5,
0x100000000009c5f07b00000000002c200000001c508000b7400002278900000000341784ec000000000000af800000f37bdeb000000000000000ae40005c7b2c72575a4b2a8ab2b0ad00000000000023d8f23b8e80000000000000000000000000f609000579a06847ed600036000d3c0084f420000000000000000000000000,
0x1000000000000000002490bf499200000000002bf000004f1765d0000000000000000000000000000000000000000000000005b827bc16d0000000000002ba0009600000000000000000000000005e9f27b40000000b180000000001f15400061800000000000000000555755cc00000000000000000000515dd3a0000000000,
0x121d8149800001b7844000002d0000000000324000000000000003030000000000002174e26f00000001f954c005e4506400000231d58000000000000d94002cd6335da3002db908144e62f00000bf51313c00da0008b292db4000015c0000000000070bd38c00000004bd36001f35a8007b8000000000000000000000000000,
0x10000000000c880000000470000025d0017ed647d410007d4000019c3fb4e00323001f600000cf11fd6c000031c262231eb26000003c08998000000004300044000a1c000000000000000000000069e7400000daa94a59f811400000000009770e72000000000000000000000000000141b6800d2e4000000774930000000000,
0x11cc349ec0000000a22efa2400000000000000000000000035d62c00001830030b000ba1b400000000028280b3e0000000000000000000000000001280000088400c7c00664b60000000000620f86580000000c54000021483b3d003333ec0000000000000000000000c34000015a6574d00000c508b638009891d56000ce800,
0x100000000000014492800668006ec001ac6600000000001a45336b450033767800000dc31902001b3c600000266002d8000fd86a45000000027d17a040000091909000001285227a73c64000000000000bdf54002341f1c7000ccd28a50006811dc000000000af060d4001b200341000004b5489c0008cd370fea23dc653aef1,
0x13a400002779ba0b0000000094000008147f18c000000039000001a973c00000000f000000d5000000003208c0043c000010b2218700000000c2000004293e82800000000c6a00004404436000005bc0000000b4d35b500000000000000000000000000002f1c80008d57501d2042096470000000192190db000000000000000,
0x1000000029aa6eac000000029caac0000000a7622a8ea4a9aa53940000000000000016b7ec0000000000000000000328448000008e000000006f0f8003a800003274953d0000000000000000000000000000a7000002dc0000000134130000000000824d631c000000030000001aa451cb000003980000304000000014f2c800,
0x12027fa7d2e0e6aaaa6a800000a7ac9b22c700000a843706438002553781b004030036c086a7002b80000000000adc000000000000ad80000000002b5000000000000000000000000000000ad0000000000000acc000000000000ac8000000000000ac40000000002b00000000000002af0000000000002ae0000000000a66ad,
0x1099ac6aeceb36ccb2f29344000030ac26f90000000000002c3b06bd002c0af000aec00000000000000000001ad8a0ed3b9164fd1b519454691964e0881e069665895dd9760f4000000000000000baae9ba2e7939d2745d05f251941cd50d7b45c000000000000592308ba2bb662d8a8f26ba44b115fb144389405c325238022,
0x100000000000000000000000000000000000000000015100000000000000000000c8000000000000000000000000000034c0000000000000000000000cb2e600000cba69cb4009a000000a48017d600c493c000006017d1137cbe284004880022867101dc00300979e077d18000008ddb1586ca2d28500000000000000000000,
0x1000000000000256bcc000000000000000000000000000000000000000147000000000000000000000000000000c78000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d4e6b0000000000,
0x1cad91bd00000000000000000000000000000000000000000000000000000000000000000000caa0176c000000000000000000000000000000000000000000000000000000000000000000080e5a0000000000]

def c_Kw : List Nat := c_Kw_0

noncomputable def c_K : List Nat := unpack 10 c_Kw

def c_P_0 : List Nat := [
0xaa05598a14c800760a7d55e28532001d7a9e5558a14c80075aa7510e28532001d5a21553eed4c00056aa71547bb530000d8a9b54feed4c000146a69537bb5300031429954b8895230e17989551806040d0911627545c781c03a1badd950e29443d489686e540ea94ff8653c2894ee1b5398754de1f5358854ce2b530003dda98,
0xdb45706bcaf1ad0846ac0271e071d4896bab44228d4d1b1536ef9533ad53beed4c000f0ea9d552b7c50a64003c8532adb14299000f1954ab5c50a64003c4550ad314299000f0d53ab3c50a64003be54cacb14299000ef552ab1c50a64003bb548ac314299000ee151aafc50a64003b7544abb14299000ed550aadc50a64003b3,
0x804e3c0e3a912d54eaa954aab362a6dd5a21146a69d9aa0760a7fdda98001e1d55aac012694379a31412b8180a400a27c370a12146a5601a757f7355f5b657a6bcaf1ad0846ac0271e071d4896aa75546c54dbab44228d4d3c4550ebd4f7bb530003c3aa95560c25786d148014d100913e13050909352af0d3abb34aaeae3ab9,
0xaaa58de1c968000de578049a90e269c6f1a517a68c504ae060290028a135227c18dc258b6e5132ac44aaad562a9556a9d552af4486ac022b15886b42171e070acd619af2bdd48969b1536ead108a3534eed523b053ead54e000f0e4b4049a70e06945e9a31412b8180a400a284d409f0626a5615ba5836e5119af2bc6b4211ab,
0xad041ab3d05ace00084a9a2ad0649f4d627b44e9cc50a751049dcafa791029fd55f8725a0003857f2f2ab0d627c0645e00aa7b1be5dc10f8725a9fd5597b5540003816e2e05c8ba2724e89d93c71f538895589ab55e6a956acd556b3154acb54eb28d72c956aa73dda98f0e4b4002b244ab23c392d0009fd55ac7f0e4b40017b,
0xd9d55800c85a3120e580849b08368c0040010064b886a2fa2e6bc0380221e0000071e61ec5c0220a41883d580032120e48396082e8b8040010064b886a2d2168b28b9ae00e00887800001c7987b1300882906aaf457050700080024180180325c4351510b452424d6d1745001c0110f0000038f30f62201105aae09a84568a0f,
0x9b02168da119b60100040192ea2e6d50804d41eac106aaf416ab80290ba68ab5968e163c6d18b2356246cd8823461c0e8bb0152f2ab10981a21e00003802e3ea713c8814ee57d3a8824e6284ba8732e6160b88572de2fa4cad39146ca412338fc6c63e232afc1ca3d0330d401836ad22f6aa83795e000ddc383796f6dfdc3b94,
0x804002024b000325cc381d00700443c0051736a000d7f1e4231ecbb92e00c1acd906d14922cda480180c7cdb3142c5088dbc192c2430019072c0424d810b46c1c451b7d2632d41db862612f85f8a404a82d6b5195aa8345151b25e83d6a51f46e1bcaf3bb548ac912fbb530ec14f80035e439089770125800190d36e41cb0109,
0x86b06723886c7b0e61bcaf0006ee1c1c517555c01836ad70d60ce442388f61603795e000ddc383842e68d80306d1481ac19c8014b1ec2b86f2bc001bb8706f85c5138060da290358339005923d8be0de578003770e0df0b79b00649f4d627b44e9fd55f8725a000382724e89d93c17935800c859b92126e08390c82438886963,
0xcc314c5cd1b3852cf2f47297144e5bcd837d2632d41d9793589e51e2774769d51d273473675563952cd334723862612f85fb7e2cb2d871b7a3772c8873782652c0608711462901280700443c0053455a84c0d06f2bc5ed552b244beed4c3ad53aebd4f3b3540eed523c8532ec14fbb8546ef95300035eddf8f21125c018369ba,
0xa130340038f21061c42d1480100643c0481b860902099b800e0080290ba68ab50981a001c798732c2129000080321e0240dc3037904c8600700401485d3455a84c0d000e3cc39961072c000c859bd212900839bc86243c0100100a8fd968e16468fa4c93491e6e8360060d60cc869638f64b804960a548f4bb0152eaab9c5933,
0x86a00c1b452480180c5115d1c48545cd70070041bcaf0006ee1c1bdb7c2efc7a0941901082906a2b00200d208055b4000034190114758a22b00c1ad1906d3751f51a48e47cc4515b225b3050704271061bcaf0000e0de5c517720e024dd04d41e8bd06a2d4168a90981a001c790810d454b610704d01206d06a2c4168a6099b9,
0xd1735c018358330da4d23d83a930385878e265842c020010066f28b9af41c13506a2b41690c049ba8301d20990c00e00a9a2ad4260683795e000ddc383796f6df1c53942efc7908107378018358330da4d23d83a9303858793565843e0990c8606f03795e000ddc383942ef4d483803378abc028e26246cd8703a8fc6c63d033,
0x8c22de29cb99c02e203cbc96892691a42a4590e9123f9bf8f64d8bdaaa000d0dbbb7b702e0dc79760e26e16e2b00bed24df1ac0126ac2f1a922069c6f1a517a68c504b50766c54dbb053e000d72a6550aa9562aeb72294da9ae4226d400212a2e6b80190d5b642cdc9093700008310e8266bc26a0f35e834d720b45000109210,
0x9c283a13e0f93782e139938a86321d58d9c162639a49a4690a91643a448fe6fc380060da4d24c0e165842c87800a68ab50981a0de5780071e6f6e05c1b8f7285dc350053726b13ca3c4ee8ed3aa3a4e68e4bc015b3aab0baaae2e68d8b8a272de6c0389b82f6aa8003436f8dddbcb7b6fee05c1b8470ee29c7b942ec6e00a975,
0x9c656017dae9c56ae5adbe9c4358026dc9b5356178d491034e378d28bd346280d78a3992446618a61480140100113e5a8029b9ba25a5538ac5522ad558aa55a2a45084300e00887800e3e084048c3564894d8a9b788aa1df2a6146a69e4299756884005b32ee1c4352ae6f6e05c7b837286e40190d5ba41c1e10b3864241cc2b,
0x8a914210ed9016e3e08559225362a6de1aa776ea89daaa175ea7851a9a790a65d5a21000ddcbb8712c000c86ade2166f61890f00400484a4020e5800290b00e00887800a68ab50981a001c780430e65842c0190906841c41c2c08909849328108c885690d2c242c48c9438f23924c18270e452438b2dac50485cd48f71cb6480,
0x81c14210c51a9a75ea79d5a210016cda1b4635a6e4bbb7b3736d89d3802ed6f09cb8e2eae08ba5ca2e76f8b92b00bed68b8b4e2e0d30b7b463906b0049ab0bc6a4881a71bc6945e9a31406bc51cc61d32e8744b81272c8870a400a27cb55d12d2e54b74981c2cb085aaf494c3c7386b0671ec9b009186a9c562a9156aac552ad,
0x81d6320a58a00a354024d1adf00e00887800426068d385a352164d2860362a6c0071e010c48d61ae96b30e64cb8458024d79bb356178d491034e378d28bd3462825910e362a6dd7a9e000a99542aa558ab9bd1ac14a8ac0190906841c4190d2c242c48c2c0890984941827000087315646ca401a2800a2948709f06b2cce44ae,
0x83d98404a5a02235e0944f00514a8acd69b968e185898e6b062ba3f817e3e085538ac5522ad558aa55a2a450843564895daaa1362a6de22a877ca99d829ff76a6051a9a756884001774fa022d9aae0dad0dbd22d2c643001a1009a83c6220b49642ce490707883451109073484bc41d09f46c8941709c01000803450ca015322,
0xd2910d49c16327056c840f31f0b731c9e4c118d2fce55ca2777104adc22f2e3831b880a4e1862c9218523057c8a10af0d53bbd54aeed522b244a001091ab13e0150606d2ea8c80306d0a21ac19c840eb1ec1d0712c01bcaf0006eec39c03192ee8bc28c840eae04283181296f4311aa01268c3b4b8458694301a90b269c2d4c8,
0xcaf1488ec0289f044284084b50152b83b8a52f828d4d3b053eead10800012c3d8a1ab47402c9dae5286934a097b27e7309e97a28a063a9838001c790890748c8fd1c85348eb9122ae3486b8920ae147eb800024865b5a11b24320c00d0504d21a8a8878004260680071e0104210610a41c8411a04d41e72d05a4c4220b697896,
0xa4300c1ac2306d1d52044847a1ce1c46186f2bc001878096ecdf58a17748014d23ae948aba121ae7482b991fa4d4920d80075207850d1f00b28231c9f87827a1709d84588c25ca1a4e000025a114407a8f003cb40446b00489e00a6bc129a30da694379a70e06a4388a1020ec14f9b153628d4d7bb530ac912bab442001a41aa,
0xbb053e000521a9558014509ce13e08a5b2ec96a16851a9a766a81d829f000290d3a4d00a27c1e8a110f324304b25d628d4d3c4550ebd4f0001486952300513e0485093d9861da582ea146a69df2a675aa74000a4346914049af39a6a4389a70e0694379a30da6c54d800354dd8d64af4888ec5285f95c070001aa686ac1a41ad,
0x83801891829837110914e8a433a0904e7a3f2f711c6383b06e9241b00061dd49a183c282ac429a47228914bf54a0f20e00603711090d2824149e8fce64470f00ec1ba4906c001877526860f09fab00180e4be83711113075c470b80001d3436900f09eaaf35e41c8600021d04d5700514244c4f82297cbb65a859146a69ddaa4,
0x9d3482749b02eea941e41c00c06e2211f9168c894a238450760dd24836ea69441e97f5622c2d987a6ee4da3d1680e06b13b8ed4ea4553993e4f23b0d8a9b146a69d5a21790a6559225f0e4b4003432f24ed59809352ab0d3a4d34a918d1a4535e094d587735a07052830362a6fdda98564895d5a21000d0d87cae5641e6a5914,
0x80569090c5285f358025588b0b661e8d186d34a1bcd38703521c45081035e735bb9368f45a0381ac4ee3b53a9154e64f93c8ec564895d829f146a68d8a9bf0e4b5d5a21000d0cbccaf354734049ad0be6ac2f0a400a6bce68a10206a4389a70e0694379a30db2b95909f2d4abceadd12d2c388a3952dc91829c983a8914bf243,
0x9070e909ca042119106459008002c880eb1c27ec50050051c400c9acc20252f058cb404545cd741355c27802a1303443c000070042942f71f0086a8e68a10212b9592af3ab6cc3d37726d1e8b40703589dc76a7522a9cc9f2791d8ef9533b8546ec14f8a3534ead10ab244be1c968006865e58793603edf43ddb8063200eb09e,
0x83aa948f89d9cd07d1ec1d3772c0001870712ee5f829a452fc90ce9a413a48fd2980049091aa59680a691c8a2452fc90ce9d4a0f20e006037110904a123f2f511c2e13c0165055893f560c3c9b13b56650d1f03d2fe9241b1450300ec1b8703589e4762771da9d48aa7327dd4d28f8725a001a197926c00c86941216324848ee,
0xa7928a9dca22752329cc8c06a00c5d80a86d1d45cc2c1710ae5bc5f17926c9fd55f8725a1bcaf17b554001a18706ec5d23da430be6b0598a400aac57789f06a9f413dc704d6c80b57f102e2ca1b7607c9e044c8e21b1ec3997926c284080a3534ead10ab244a001a1f526af2bc389753a60301c87907a45e2384506e3bc00343,
0xdb24f86b15a0324f23313e8274f63c2c20cbafe190360060d61193ba584ea95d39a569022d13faab0de57bc392d000d0c3837d6ecc3cb9ab30649e52aa775e49f413a7b1e15fc3206c00c1ac122753b09ccebc950325e49b7534a851578c4a1949fd5586f2bde1c968006861c1c8b7627a91d879714a209d3e032afebc13d91a,
0xc5013113066c4708b718264b40444e80589e00a504ed13f4b24f4a31435e65140c03b06e284080a50bfd4c214ae0386b15a17926cac45848414f23cec87107d1ec5f37702ced550ab244a1bcaf3be54cec14f8a3534ead108006876c8b7a7c56aaca57a4461c2f0d580400c0838f038ea42ccbc9366ee059588b056489400343,
0xb14475308094bc1620200089e00a0147100326a2942f51735d04d572af3aa84c0d10f00001c0130e19dc7c021aa4882840837702cef9533b854628d4d3ab442ac912800b646b2579d500a284080a50bf2b80e0a3534ead10800686ac04f1ad56c18ade050970039c0051698470360060700303586507a46c1b888714099a4007,
0xa0c09a42001a0f18882d25907079484bc41d09e01000803450c6414b28054c880eb1401484c0d10d2c60240dc1355c43c0010b453c7c100071780018721096b30e64cb835692c0306b0ca1c4edc8f3b21bcaf0004e41b1c596f56e8a908963001c780410d2c600c86941216324848ee20e1d2139408423220c8b26440758e13f,
0xc261240080080549842d1480700484c0d10d2c60240dc1355c43c00000e3cc8d9032661c8415d0f14181348400341e72d05a4c20e26a97896a5221a1298021e0010981a21a58c0071e640c98042102140152600b282bd49eaf40005109d14227d1255c80c06e2d41c91e07a25e2d899890476238450000e9a13576884ed5c0f1,
0xc824b72045a47b0b01bcaf0006ecdf9be97357a018358240da05c3883e92a0663f00f8f615dbb816b6610dbd8cfb6e4283795e564895d7a9e756884000a17225c55e2b74e63cc369470e20fa3e11f8f62f9bb816b6610dbc8f2b6a427c392d564895d6a9d756884000a17165bd5d8f14181348400341e60505a5a20e20e951dc,
0xa3f2915944dd5b5ef54445d4f4bd578f083b06e003a9312628c61a4b5d688d318f32365091d5f9e028402e2808a2829749f9df27a7781e2be28a06000752630d25aeb4caa1591212404884e95f80b27a11ca08f427e776301828989701c00c2868f81d83728a0601b87c001d49a4b5daa15909d03c57c01836af60d61183883e,
0x80326a0147151735c84c0d30e49504d5710f00001c0171f4486c54dfbb530002d9aaf14a890989ae36b2d41daa7158aa455aab154ab454db8388ec14fab244a002d9b7d55c29520a3441a90804a5fa3a9059610fa68ab50981a001c788410a8330c58a21041c00c8780c0724781e9178904749d2bf48a60c1b87c482525219e2,
0x9730cc5c41f9771865bd5b87000c9d43ea732401ac395981eb648c257f3c69dca52791985ed5506f2bc002c2b770d8d5da13496fae2dae8094fa890049ab5f06a5561a749a695231a348a295121af3546b4681b1537eed4c000b66abcd50093565f0d491034e378d28bd346281538ac5522ad558aa55a2a4d68d035e6a804001,
0x8824e6284bca602ea1ccb98582e215cb78beafc1ca3d0330d401838a42686071be01f95e0d6dc0314ee5293c8ccb6405bc392d4feaacbdaaa0de57959225756885d829f001615bb86c35a0253e09f484054b88a52de5924087b2ea224b98662ee30cbc9214ee5293c8cc2f6aa8005850129f1be871484758bc0159021ecba889,
0x96f694799a31c8688795a11e46fa9055805f99a392630e998629a5f0bf97a3965d0e897024e5b0e396443a580c195c0c05200513e9093b94a4f23305084355e6aad90164feaafc392d564895e4299786a9ddf2a6776a91dc2a376ea89daaa1766a81d7a9e75aa75d5a21146a68005856ee1b0d68094f87208d27a0645d80aa75,
0xcb437cd202027c39028421db202cac912bab442f11543be54cec14f8a3534002c2b770d86b4049c80649ec8d0712c09d48ca732305d8dc3953e4e38bab8b2dae18f8b853e0df8f7b783dce08ba3802ecde8bbdd13db728b9dc72d9708f65c130b6e8f5db43d56f8b95bc2736d89d3613d2d68b8b572d6d48f43513ced38b834c,
0xb4c6a80e516a2f7021418c094b7a18a5c22c62612259986b6c33dbd22d68478ebf0f68f60e9579aa96808a610129900f78f80461e1de57835b640595922576aa85d7a9e756885e22a877ca99d829f0000213eb7735c27cd61ab0da5dd12224686071ae00d714099ab0086f807e578359900f6e304c98404adc03113c0145283b,
0xb1564691c9a80100a3880193500e00a09aae21e0028b9ae4260680071e010c3c710152ee5f8b883f2ea224b98660e0018b7ab74e6be93b8d12f6aa83795e0016213c2742f0c39c586a0d88bca12400a64f005a451f091ca5a432448fd319414c450d7c83d1144fcc413b131574c3d554c31647bc512385140c24906c003a9319,
0x98a6a23ea301f38a83e4d78254ea2093c88170853ee014e71409ae304c7200bae606e702142de86213c0145087e14a0c2578ce61e38b8f8042f6aa95922576aa85d5a21146a69e22a877ca99dc2a3f76a60001ab0100f4bc1ac4fb5fec44b927e6b80593b22e4fcefa3f29090cc4d5e3c35413213d29a504a60002885081ec51,
0x81d62802a610129680884f0051421f8878000760dca28184920dba983821a58c528302f24d8d681c95e339878e2e3e012bf027b1248c9e94d2825322808a77ca99d829f146a69daaa1756884001ab2840201eb434fad325c93502a5c40c9754cc5cc4e16f14f250464884cb21428977448dd83206c45e1ac7e5990476347db5d,
0x93b35c0144f8121421fa6181d9700a5919e1630bed231ae14a0c2578ce61e38b8f804aa898eaf948146a69df2a676aa85d5a210006aca113b47e020d72344228e507a6841a99c83003216540848d221e00086963001c78a113b47e021231ae4688451ca0f4d08353390600642ca823e39a4246913a0164fcd754b2d091c9ab22,
0x80321a504858c984e502108c86440758e13f98404a5e0b113c014848ee20e1d0508108322ca572b26848f05297c6288e98701b826ab88780028a063a9838e3e011df2a6770a8c51a9a756884001ab07a024f080320e1d08595021234886a6a8322c923a696288e98701b0106baa5a5347c45e09aae21e0038f8040006aca103d,
0x8152ee1d4b88192ea278b98b490a2764a024900118350060e2908b7ab70da1253c8814ee57d3a8824e6286c4054afc09d3e0b35624e4bc936702140bdaaa0de57959225001d4987343358c66de37d716e45a6a4a02a5dcbf17107e5d4449730cc5ed5500061c5e13a2764f05b838a42016504a613d29a000a21422744fa28a39,
0x93d29b128fa450114000a2318698d181ea4a1f4d40c2c541f2ac05993e4729f49ac50114d352539005ce281337c03f6f4315cc0dd718265c029d6e01889e00ac604a0a10fc5140c7530704ecd70a50605e49b1ad0392bc6730f1c4024f0f1f008ac912bb5542f11543be54cee151bb053e28d4d3ab442000d594207ad0e5c935,
0x83095e3398c8292f6aa95922575ea79e22a877ca99d829ff76a61d5a21000d0c0430e7166ae5c34c13e94c8a54a39a9186923f22c4e80593d4a64fd5814156250d1f03d4940ec1b945031d4c1c71f04001c5e000686c398c34c212d192980c0723f41b88889432a2385c000d0c1d3460784f52980b27e9b09da6b286780a094c,
0x9731691fc69c940492002306a45e5bd5b86d15c9e440a751049cc50d820c362491d7e04e9f059ab1274d192990800642d7f1075fadec67c165f801000db730d46c978034512c82439005c84125b28054c880eb7c03ec4916314015730374c807b308095b80632d01117926c43c00753070434b1f1f04001c5e1ad0386bc128a5,
0x8020020142731b318c4c2417101e5cc7f4bb4db2cc43c7f1a7238328a000a1a91796f56e27d29a130345e49b0a51261b457416073078c5c2d06882cd6a0d1e20240dc1355c43c0071f040ac912bb053e5ed553c4550edd513af53c28d4d3b5542001a60066f4d0cd5cb861d622c1a724e89e084b8b4a6054bb8e62e2064ba89e,
0x9096f0c498f323628e45beb852de99c2e13c0171183c93b1a40e00613f5605055894347c5140c0371df52cb424906dd4c6e800075c79a1b0e2129181e26700c1ac230711132044f06f2bc0013c06c6fa5d5318466f807e4089eb70350ba01596a028bb88462a04e4a024a3a045c802e420136e608d41e5466482aa469b994844,
0xbab44228d4d3b5542001a63186f4d0cd5b0e4fb60c8495f5724fc7c93b60050d7fc483eb1547d03c4ce91d5fb451fed407db48080d7011d814df6307e5840cf6602086a00c1c4edc7c23e5140c7531ba0ecc6a731435f813b290880080080509d0581c80903704d5710f001c7c100072a50b41a06f2bc001a6318686c393e86c,
0x85b6fe9c1898486f23c9bb8169842da639249823565f913b766a259887b6a426d98431400144f84cb8e099c5a5385a0d20b0392f24d8528939722500481b826ab887800e3e08003952b1248d398a14ea2093b95f4f2206bf0270da2b83795e2f6aa959225770a8dd829f788aa1df2a6786a9ddeaa5776a91d9aa075ea79d6a9d,
0x84f4208a61518e838724528939722500481b826ab887800e3e08003952146a69e1aa7760a7ddaaa1000c60d5b0e216908124951081a80317602a1c52116f4ce5d53197357a5c55e38429edf00fb9005d70181db81a973046cbd27f2d4054c9054c7581315026ca422525603474088020028415d00509cc880eb27056c840f31f,
0x83b31b04d5710f001c7c100072a45e49b0a51272e44a2b244af11543be54cef5528a3534ed550800698c615837a68ed0cd5b0e29a451231680009218754b22802c9f9f3276c10a19e02825309e94d8c262a2808a28a063a98dd0766340034c630d741e94c00a2849209f04531815cb5014c9938b1502600800d2e16f47408805,
0xab0282ac4a1a3e07a531ae023b30105c802eb982366482a6527de989f64188d1088550d48be949257140999081eb8c2da608d51400144f81241e3126181da4263d918920040040284f84e20e1209a8380f0830032169088495f0da2b93c8814ea20ac1061b1248ebf0274f82ccd681c21a58e578ce01206ca28184920dba98dd,
0xbb7544ecd503b053eebd4f3ad53a001a1cafea4d318a8a5354438dec314be42801b2c60c41c3a4cc3f4434fc90960b0645909e00b070fc314474284080081c52b95930e29a29449cb912843c0071f04001ca93c853228d4d3ab442ed550800698c615837a68ed0cd594d0164f42e13b1311183cc512380e0060371df52c8a13f,
0x8a40d69ca400c0b1248cbb1b84f82cdc71fd7164cdc313070a59dc01fc6fc595be9316f04c9bd1bb7047edca9660e228d589ab6ec910d70092f24d8d186d34a1bcd38703521c6580c196443a5a83b96c38e5d0e897a3965f0bf98629a630e999a390d696f97024c3795ef76a60d8a9b76aa85e4299786a9ddf2a6776a91dc2a3,
0x85e6fa905bd22b55e6a9bb07a55a2a5558aa5522ad538acb64754d696f99a3926491198c3a6618a697c2fe5e8e59743a25c09396c38e580c12f24d8d186d34a1bcd38703521c6572b2ea63741d98d0de57bdda98362a6d59225790a65e22a8786a9ddf2a6776a91dc2a376ea89daaa1766a81d6a9d000c3da1b4c14a48c0306d,
0xb4361e27cb995f35e43d839072180020990c55d0480d90f000c3c7871f1be00004d7e4f654939b2924d0b41a4952004200186c00c42c4886b4e4435154182c441cde589246844970081c443c001763709f059f1f040e44ff38e3fae2c99b86260e14b3b803f8df8b2b78264e08fdb952cc1c451ab135601c6b1ae012c54871ab,
0x9b153628d4d3ab44304c860006865c40489e2f8ad9588b0358912d987a5648940034395e278d53762de6d5578d0552c2553b0835802556a2655688cd7931b70710d186d34a1bcd38703521c65a83bf76a60d8a9b564895d829f0012bc529aa6fa4c41f0705671ec2c37c03f6e018b7702d6cc1acae564ac912bab442ec14f800,
0xcb4044278028a53fe5e49b48014b2540c945031d4c210a10212b80e06f2bcac912bab442f11543be54cee151bb053e28d4d0006865c4d683d31a0c93c8cc4ee5293faab0009c93a27c4f5614a51c8b089d0d60094e80fcd78a30e089dbb16f0da291be9313565f052005900294d186d34a1bcd38703521c45081095cac98701b,
0x8371109f10030e562914e8a433a0904e7a3f2f71793ac4718e5e49b4950320ec1ba4906dd4c2103d31a1bcaf2b244af11543c354e001a197135a504d58274f8642bf86428402c3600628254c9f8f927a3ac9d8cd0d60922d9278aa3e83887b89a46dbb8167200b9ab0086a0239be01f69001ed9835b981ba610129782c6dc031,
0xb7c03f6cc1adcc0dd6e018b0e228918b409e00b5283c8a50760e0064b437c0dc4434855f11c2e48014a0ec1ba4906dd4c210a10212b80e03d31aac912bab442f11543b053e28d4d0006865c4d693d35e018358240da645c802e71e4eee606eb964f04f17cb2c35e6309f0e20fc040e26b48053a882e3e1fc1c00cafc09d23053,
0xf8725aac912bbd54aed550bab442f11543b053e001a197135a2200306d0c81ac1237702ce40175b306b7303709e00a29488cc838a1c41fb5c6149d4410380195f8138371109f1014603e711c3c17926d2540c83b06fd4c210a10212b80e03d31a1bcaf2b244aead10bc455028d4d0006865c4d693f36a9443887b6ee059c802e,
0x8640d80193a9d80d60903887b712255c08506ee059c802e6f807ee28c6b7a18ad9835b981badc03113c5f0040e297003a60028e3e1fda611c6a83dd8711448c5a01c00ca947341b88847e45a2c0b88a02622384527402c9f9b527a6bca09ab2868f81e98d4920d8a28180760de5701cea610a400a592a065399d74feaac3795e,
0xab4356010030204fac2f8f03835a22051a9a362a6dd5a21564894003432e3d4cc680b28231c9f87827a1709d84588c1e41c00c06e3bea59524920d81d837ea6950003432e20f0a11442a40d44f17cb64754040e295cacb8f87f61c4512316835a221d5a21000d0cb8a48a96548192771a29e46c27b2a49f413d890936443457f,
0x9b153628d4d7bb530001a1971284278be1bf0e089dbd22b6fa4c4d585e55e6a9bb07a55a2a5558aa5522ad538ac148016d91d51420423f00f56489451a9a7568840017135827a579ab2a450d1f145031d4cc68006865c41e15244edf498871146290029ae01227c1a9a90e269c381a50de68c36cae56428421b760f4c385e5b2,
0x8d3b1680c35006990234368170e271ee682e706551bd8cf4f8ad09d9ae6261238f820722af2dfa769721fadb90a96621ed9843354024038bc140014d4aac34e934d2a46346914d782561eac85283095e6ac0497c8fc03e4306992a064d688828a063a998d078549df2a6760a7d592250de579e22a876ea89daaa175ea79d5a21,
0x9a30ecdf00f8a50766a42c9a70b5730374c807b308095b80632d01109e2f91f807c8014b2540c9ad1100f0a93af53cac91286f2bc6c54dfbb530ec14fbc4550ef9530006865c4a11354593085b4b41a971c135b903ee2c3537d0cf64c25585080d5c93b492371693bc4c1d64f00593f4d850586c4a3e9149863470c2d3caad83,
0x8006865c44118a6b808e3030eb302319402a0d8018d50090d6090d78257200b8d28603461d85283b352164d385ab981ba6403d98404a5a0220de578d8a9bf76a6159225760a7de22a877ca98004943580f4a1a7d0e027cbe186964122db0cf6248b1bd0179724d4049e1e3e01036006354024358240e21ecd78257200b8d2860,
0x926722091e22a8564894000a13561acbbc94110186c18d368c7d035006896c3c368646f633d898486ee05adb90a96621ed984335402450005352ab0d3a4d34a918d1a4535e0945283095e6ac4f97c0e20fd3a882afc09d3e1902844d41e152ea6634d688892a0663f00f2f24d83795e564895d7a9e756884d8a9b146a6bdda98,
0x8a13561ac1e88829ad1925145031d4c1c71f008001a19ab560de98c03d69853423481120df00fb156256e06a4b54593089acc8622ca0424941112e43f71f008c4c244b310eac912bb053eebd4f3b5542000d61ae1426ac0406b2ee22032c8f15ae28133236217185b2b244aef9530001426ac359779844d446cc905573417329,
0x8a790a2749f988276262c40548a2c4da614d2f24d8b88825622c18984896621dbd8cfb6e4298c8299721f9c0850b7a8118f85b97e44dc3979b866a4a2818ea60e38f8044f220436864afc09d3e2b46ee05ad98432ee2200481b61eaca57810788aa1df2a6564895d829f2f6aaa0990c756885ddaa476aa85d7a9e000d0cd61ae,
0xb7702cc3d5971f0096cc21caf0206a8048a000a6a5561a749a695231a348a6bc1286f2bcac912bab4426c54d8a3535eed4c0006866b04f070148221164c811b3085b5cd05d71c13391082e2c3559904764c2535d314d5c93c6062d168a994001650d8a93d4f11598a4b41a8d4c35db903f63c80b7d4c72284297402a5cc4e16f,
0xb2c01042c0190906842c48c2c4e7060b100021c43083314650024a90032168c4848398368c20ba2e0103898b2356246cd8703a9048ce3f1b18f40cc87800e3e084003776f6dfcbb90c20c1aca680b27a1709d84588c1e41c00c2868f89fab0282ac41e88806e3bc35006a96450368644920d8a28180760debf027ea60e13e2b4,
0x9ae0126ac2f37a456df520aaf354dd83d2ad152aac552a9156a9c565b23aa6a4389a70e0694379a30db334724c922331874cc314d2f85fcbd1cb2e8744b81272d871cb01832b8180a4110ead10bad53aecd503b5542edd513b8546eed523be54cf0d53bc4550f214cab244a6c54d86f2bc000d634313c1c0440e261c42c0071e,
0x9ac13c220049a922069c6f1a517a68c501af1466ac2f0a400aabcd50a1086ab454aab154aa455aa71586c54d8a3534ead1080035827838db312642c04952652499968e162a3024a9009324d2408a40d80183594d20e6f086a2a4224b887800e3e084bb1b872a599c89fe71c7f5c593370c4c1c29677047edc01fc6fc595bc132,
0x87b2f24d8b88826f807edc03170853ee014e71409ae304c628028d500935e0945283b34a1826403d3461da61012352164d385a9680884f0882f6aa9d829f362a6ddf2a6788aa159225f76a61dc2a3000d0cd60711400e987ab22ec054ba8732e6160b78be8f40fa579d56ee05ad98930e0220bc9362e2208bdaaa56489400343,
0x8020068a19101d6280299402a21e0038f804354024d782514a0ecd28609900f4d1876984048d485934e16a5a02213c220388a0826431d5a21564895deaa576aa87c392d362a6dd829f77ca99e22a8f76a60003433585bc548274f8ad2bf864b661e959225000d0cd606d6ec28c0a97521a5cd1c1771805bcb248f2872258bc81,
0x9aa0126bc128a5076694304c807a68c3b4c20246a42c9a70b52d01109e1101c4503c354eed550ab244a1bcaf4132186c54dbb053eef9533c4551eed4c0006866b0b98aa10d4a02a80400284125809036c3d594af06b6c80b376146c840f4c118d2e4315c412b6f0283880a4e002886c56e9cc79c8c2ad21053b8a04d71826007,
0x812352164d385a9680884f0880e22820990c756885e1aa777aa95ddaa4564897c392d362a6dd829f77ca99e22a8f76a60003433585d455896a5c2dd9382b42092e6393c97218ae513bb78141c7063700144020010d80180481b0d61198795f92440a4209c9022d1be01fb700c4038020068a19101d6280299402a21e0038f804,
0xbbe54cf11547bb530001a19ac0da28c16004003498168090368415d30f564c9c15b2103cc7c2dcaf06b31c9e4c118d2fce55b202d7289ddc412b708bcb76146e3831b880a4e186286c4c69e4c949218523057c8a10adf00fdb806201c01003450c880eb14014ca01510f001c7c021aa0126bc128a5076694304c807a68c3b4c2,
0xa2500027cd59770d6e045e835b64755d5a210006b04fcaf158aca5783561c06ed9016010891bb0a3354024d782514a0ecd28609900f4d1876984048d485934e16a5a02213c2213e0324f6468388a04ee5113c9454ea465399182ec054ba8ab2e2208b98aa2de2a4bc9367568860990c5648953faabf0e4b4bdaaa362a6dd829f,
0x9a30ece10a7b7c03e2941d9a90b269c2d4c807b718264c2025700a75b80632d01109e1105e49b1711041bcaf27f557e1c9697b5546c54dfbb530ac912bb053ef11543be54cee1518006866b01c00b28254c9f8f9286c689e8eb2763362d9278aa3ea2691b000c54a23496a2d5c1e8de052c618ccb90c52118c5bc0a0ed550ab2,
0x8a3534ead10fbb530001a19ab11002c9e85c276116230790700309fab0282ac4a1a3e07a3781b8efa9645187ab295e2b1ab04a6a03eda4040b241aac60fcb0819c350060da28d3e0324f64693c9454ee5113a9194e6460bb0152ea2acb98aa2de2a4388a04920d8a28180760dfa983862802b8f804354024d782534a181c5026,
0x8646ee059c50266f807cb995fb660d6e304cb700c4bc9362e220a5701c3580e1398a14f2204bdaaa564895d5a2177ca99d829f000d0ebfb1561e27c5000321a504858c984e502108c82123b8838746440758e13f8322c98a23a98404a5e0b10103884f00521e001870ce14a17b8f80455e3405081095c070d603877ca99dc2a3,
0x9e6688795a31b9698439bea4199a392630e998629a5f0bf97a3965d0e896c38e580c1b642c1bb16f148015582b613e283a984255e3405081095c070d60383562203795e564895e4299786a9ddf2a6776a91dc2a376ea89d9aa075aa7451a9a756887dda98000d0ebfb1561e281218710f71e873c801805d80a96f56e5d53186d,
0x9450309241b14347dd4c211ac070001a183c61c1e4db31e369088dbc8a364430a686a00c41cdd06d148020714801801c4b071f0425d8dc3953e4e38bab8b2dae18f8b853e0e08ba37e3dede0f737a2eee00bb5d13db728b9dc72d9708f65c130b6f8b95ba3d76d0f55b62756f09cb613d2d68b8b572d6d48f43513ced38b834a,
0xbb3540eb54e8a3534ead10fbb530001a1d7f61e0d40a96f56e5d5319774801b43237702ce281337c03e5ccafdb306b718265b80625e49b1711052b80e1ac0709cc50a791020207171f04001c6b3151405ed552b244aead10bbe54cec14f8006875fd8789f06a02c9e85c276116230790700301b8ef27eac0a0ab1a964501d837,
0x9e96ba715ad1716ae5ada91e86a279da7170694799a21e568c6e5a61236fa906668e4992446630e998629a5f0bf97a3965d0e896c38e580c1b642c1bb16f148015582b613e0d486961830588040e221e0038f82000e3598a8a055e3405081095c070d60383562203795e564895e4299788aa1e1aa777ca99ddaa4770a8ddbaa2,
0x87901206c038bc28a063a98421420425701c3580e0d5888790a65df2a6770a8c51a9a826431d5a21000d0d870792012509306c00cca0a906b29a41cdd0712c05d8dc3953e4e452438e2eae2cb6b863e2e14f83822e8df8f7b783dcde8bbb802ed744f6dcd48f728b9dc72d9708f65c130b6f8b95ba3d76d0f55b62756f09cb61,
0x8fa27a3ac9d8cd6ac021a808e89a46e610129782c5a423b13c014a1b1c14a7fe23b1b28a063a98421420425701c3580e0d588861c1e5df2a6770a8c51a9a7568840034307a204059434f6504a993f1f31953d45b24f1547d13d1d64ec66b604f2d580435011d1348dccc3f5308094bc162d211d89e00a294ffb2c217c7c1003c,
0xaaf1a0284084ae0386b01c1ab1115fc1ab0e0f21bcaf0a3534ead10fbb530001a19731460c93c9454ee5113a9194e64613e8274f63c2bf83561c1e53faabf0e4b4003432ee284c92780641c4e9a7740e9d50327340bd4c214ae0386b01c27d04e9ec7857f06ac383cf8725a9fd55800686d5cba8a0016504a993f1f316c93c55,
0xf530846b01c1711045e49b06f2bcac91297b554001a181c26229002b7c38c27c0907032530c04278064d5c5027740e9d50327340b2044f0a10212b80e1ac0706ac4427d04e9ec7857f06ac383c8a3534ef95378725a9fd55bab442001a1975038018389c60d61c8368f66fa906d90b06ec5bc52005560ad84f95f9022d23d858,
0x9ad3c8284080a3534ac912b43038ead108002df2bc1b836ea60d40024906c063a98350005140c0dd07609c0075306a889a181c0000ec13b1d48c5a1391dba947343800647e458358720da3d89d00b6ec1e8a09da27e9649e946b64ad63d8be2dc054ba81c2e628cbb8a12868f81e8814fa09ebf83561c1e52483628a0601d837,
0x86f2bcef9533c354eef552bbb548ed550baf53ceb54ec13219e1c968002de1c0d58a11020301c91c06e40e2818889a7741d827000d31a483c27e1e429a453a290ce824139e8fcbda4906dd4c1a80048c0f0a08420180dc3603963d18423c5a4ee0ec138006ba0f1ab13d070905be1b01480143889355e6a9bb07a13e2b2d91d5,
0x8d1420aeac88d9b12276c0a6f644074350069842d885a420da51ee382664e0adc48956420798f85b7021418c829626121bc8f2716aee63924b8a822608d597e44edea049721fa59887b6a4263e11f90829e461564e63cc0380221e0008696301206d8787795e0df8f80407609d24836ea60d4a28184feaad59225788aa1d829f,
0xbab442000b7870356204c3d5c1f00e0062440a60dc3624363e904a123f2f51842393c0164fc3c9410844ec6914347c0f4a624757ed7011b48080d544034d0a8d147fa7c0649d43ed98082e40175cc11a9ec944c905561033b29088df00fc2d0696e06a1080072d405107106c5409c261240080080505949816d1d0229e46c277,
0xc4d1e80ec138006920f1aa14110421a940556420790824b98231a5c862b88256de050008005c405270014401a280d8add9402a7140999101d62802a6403db8c132610129680884f0051422040481b21e0000380261e1df8f80490829e4615614a0c2578374e63cddeaa576aa8559225788aa1df2a6760a7c51a9a826433c392d,
0x80d714099ab0086a0239a40079900f6e304c98404a5e0b196808a3e11f90829e461564e63ccd6009356204d2a46346914d4aac34e934d782514a0c257837564895dbaa207609fa983528a061a181c77aa95daaa175aa75e22a877ca99dc2a3760a7cd8a9bf76a61d5a21f0e4b40016f2f01c18a89f1100301c8f706e40e2c262,
0x8360180e47ea7c28d18423c4a194d1c0a4b310eac912bc45500ec13f5306aebd4f0002de5e0d68a10d60f09e8a02a8e093e5bf415628aacba0acd38ca0380180dc3627c28d18423c523264f0059411044fc3c93b570d541434d01cd1425cc118d2e4314b14137104adbc0a16d0793880a4e0028b7828e50d1f06c56e0f46f35c,
0x9411424f45014347cd2d05cb739c4ed5c3560113085b5c704ce2d5db450972c49e83b04e5140c75306aeb54eb43038ef9532b244aecd500002de5e0d68a10d60f05001f6fa19edc0d4b0a1025a8076922093e1da6aa0a2608d5564895d829fea60d5deaa50005bcbc1ad1421ac1e1411420b9c8841b98236cc823992035ae86c,
0xc501151184b8094780f05013b570d580406a00d3085b06d28f71c1334d01cde479345096e2d5dcb90fd6d484cb127b1f08f9ac0126ac409a548c68d229a955869d269af04a294184af06e5140c3430380ec1386f2bcef9532b244aed550bad53a6c54dfbb530ead108002de5e0380a11400301b8b5072c862da7d89cc809f00b,
0x8a7918558d7825346914d2a4634e934d4aac14a0c257837564895dbaa207609fa983528a061a181c77aa95daaa175aa75e4299788aa1df2a6760a7c51a9a362a6fc392d756887dda980005bcbc0701028e4a1a7b27e1e19610b8ca9ea2808a88c25c04a3c28a061a181c000d878f34c2740f4508e261c8338fa7e2848e49f878,
0xd8a2ab2e82b34e3280e0060370d89f0a346108f148c993c0165044113f0f250d1f03d1424ed5c355050d3407345097304634b90c52c504dc412b6f0285b41e4e20293800a2de0a3f1f0401b15b8071acd813cb5c01ae2813356010d2003b15111330fd4c807b718264c20252d01109e00a284501ac0126ac40a731e71f08fc84,
0x83c1400301b86c0723f6308478943281d827000d19ae83c27a220d62791d89dc76a7522a9cc9f78725a00038179102204388370005bc1b9ac4f23b13b8ed4ea454bc0814e63cfc392d0005bc3808100a27c188a15776e40fb8a492df43dc802c923cec8a50612bc1b8a3534ec14fab244aead108002de1c41b9547049f2dfa0a,
0xbaf53ceb54e8002f09c93a2784ec2865a971b086b450ab9276116241f588c25c1e0a0686070a2818000d19a6354692d749f140284d118a0a00a691c45a451f090c912412095403e55d32b554abd641720d80603923c8fc8b4581711404c44823a4e80593d1109241b03b04fd4c1a945030001a2346698d51a4b5d27c500a1314,
0x93b35d1184b945030d0c0e0003565089f14007a29c0603716a0e4bec5b1331306693a0164f44403b04e5140c0006aed21a314227c501ae83c1462818aa7f4f40c8a19902828009fa024fa659ae00d69001daa82869a039a381468a12e5893d96621e5c87e9823566408db9a0b9c8abc4feaafa9835788aa15922577aa95daaa1,
0x8b01460f453800356d21abb5d2844f8a00ab0180e4be83764513066c4b4d64e80593d156d18519450300ec13800690d5ca113e6ba5001e0a30180dc360392fb18423c4c1d60ec13800690d741e13d1568d08483441a7da16044a607dc0071e01042801a0e420ca45523d42093295a3f001c79903260104299100515202c9e85c,
0x9781425c0368ce02a5d4579731fd2342948e3321b00306b0d45e44096f06e5ed5506f2bc000bb070710e2cb859217e25e23a0c0788f9a181cea60d40030e2862f8060394020dc5a83d12f1794045b4fb11c3c03b04ed0c0e0006aed689f8bc33157c828360189182103941a0f44bc5632f11c6383b04ed0c0e000644d5da9141,
0xb221ba14d22958482411239054867891f948aa01f2b20b9abc66124836000c89a4b576ba0dc708ab27e2f0a08b06b635da986b6b808dab04a6926593e0324f69fd3faab0009c93a2784ed64ec7596356c54a1322b336106e8152ea2bcb99c091a14a4385d706552dfa76712256e2a082de0dcbdaaa564895deaa576ea8800176,
0xb56094d4c35b480809f0a527b41d6106ed98082e40175cc11b3241532915484408a0f20d4700980200201454b2103d3046ab2705731c92007005c7c0200903642d213190532e43f14317cc3c3bcaf0209241b75306a5140c03b04eac912bc4550ead10bb554304c863c354eef5528004e49d13c27614364c35d8eb21658d5b15,
0xa10574c886e80903601c01314014c9c15b2103cc7c2db0f0efc7c024af0212fc89cc11ab31c92413218f0d53bbd54aeed523ab442001392744f09d850cb5b261aec7590b2c6ac6e89b48c14eb218248250a3084727802d21a8248a3e11fb232762e2b1a81aba61e2c8f70700301b8e107a29c9f8bc2822c1ad8d76aa201ae023,
0x97402a02ca28180004e8a113e2804f005805146a680009e148280028060de578000700d81a80300c07609c000380780d80604d41a3c5059ad4260680071e0108410710909a3c50604d21000d0881141e60505a5a216a0c83883a3804e951dc84c2488780042606886963000c8d8af1e01000c7180100a0b001813a4c0b68e811,
0x8cf1e4ac912800b68de475816564894005b26ee0583d2b244a001bb5b30f4c91a181c0016cd588e93c6d0c0e0004fb5fc741e4686070001ad95e395303430380023d9791c80c93faab0009c93c2744ec9e93e0320a69241b0004849191f24448014c049b1536000d71a6350688d21ac3540240a97b5545bc1b8002f05d8b8172,
0x839a964300dc1321800004b0e0365a559225000e52e890e05cac9128007217341713b564894005ca71e3e8132b244a001c55c704c25559225001711c48952f2ac912800b84e1c7c94f56489400384b823ccaa2b244a002df3831e4141592250016f1c08504e0ac912800b74dfc7781f5648940037cb7207c67ab244a002db37b,
0xdb813e0c4113b053e0025a09f044429d7a9e000286db90a10eebd4f0001432cc4398675ea780009f9676dc8a8c175aa74004b014a30484bad53a00050db52124f5d6a9d00028658914412eb54e80013f2c6da910060ead1080095c29418043756884000a1b6610c083ab44200050caf02025da181c0000f62309764ad0c0e000,
0x913394eed5200013f70e5f93629cee151800b8027c9a0b1770a8c004bc13e2c536bb754400050cbb260829dbaa200027e5ddbf24e811daaa1000286de9230fced5508001432e43f06276aa840009f9736f4311a8766a80000a1b7647ce73b354000050cb72360edd829f0012d45283b1a8ec14f8001432d2dc0d4062ec14f800,
0x83d788aa0004c813e0f5933c354e00050dcb278491e1aa700028663924278f0d5380013f31ee593b14cef953000986294530b677ca98000a19857185b04c77ca98005c613e130093be54c0026109f024821deaa5000286e293a1aaef5528001433046a8c677aa940009f983714631a9776a90000a1b864e489bbb54800050cbf,
0x8000e05c53a94e3afe1c968004e65c4a6a50ea60d40013f07890ca624fea60d40024127e51ce675306a0011f93f28c50ba98350000f09ea412845eba98350004f51f93f22dd4c1a8000784ed1f9162d4f214c800ba027c9f32778caa4004ca13e4f488bc4550002648a5222235e22a8000286e64c811a1b9e22a80017304f86e,
0xa772f23b48d78725a000bb8704f6468a2f8725a0013c97728a513c392d0009dcbb944233e1c968004ea5dc8c918f0e4b4002732ee460c978725a000381754f258503f8725a0013b9752be81bc392d0009d4ba95e40be1c968004e65d4ab258f0e4b4000702e69dcaa257f0e4b4002752e654d2b78725a0013997329e763c392d,
0x9432d0643a98350005c4bc27c28659d94f5306a0013e1782e6504b3200ea60d4001712f09f0a0965405d4c1a8002e25e13e13f2c8957a98350004f4bc27c2e291d3c962167d4c1a8003585e15827c16609559225f76a60000a435e095947bb530000521ad5624b4687bb530001579ad1a03b3c392d0009e4bc8ec1dbe1c96800,
0x96d4725140c0002844f89d4512d88b7a9835000d31aa3190720d55f75306a001a4b5d2740f2a85642d6ae4a28180005089f13a89209d5c03b04ed0c0e000688d5c9d81c47dd4c1a80007850cb523c686070a28180000f40496946c9241b00065b5a01b29c2de0dc000704e85c0b92784e49d8ba71f06ecaba98350009f0bc173,
0xb2b20c00d2005321a9a8859502123491f91627402c9e93f48e22d22958486626a807c21e000a196a001c798a3490784f8a031e06e50829a412848fc9f8000789092224627a4fc29a412848fca413c017578cc13b03850cb50006880f09f14006e909222466ae3786f145030001a8b4962ad5c1e8184945140c00068cd318c03d,
0x831b7207c0071e62964cd506b4e89e1be58e96a09c0593d1944ec5c44b1fb1647b8380180dca131f4229e81927d04766020b9005d73046cc901ad74501411044fc3c9432d49cc90277252d1425cb1228d1c0a4b310ed34074b90fcd54144c11aa0038f314b261ad3a278b1c284d6b490785090800846883d96c2341e83596211,
0x973290406c702770e3e65a0d4b864e45000514a0c25783b13e0c6dc81fb661e9be8466ee0cd3c9614ea57a4508590227a3d873001c798a5933541c035975284754d68e50016ca5783b04e50d0613f0f04ec22b0f1c5120fac4612e024b483c284d2003b450972c48a1ac012280029a548c68d229af65c2941d9a90b269c2d09f,
0xd8913ad580438f1f4e042834800ed6c4fb5305ed3407347028d1425cc216d2d06a5cb27931c924bf2276f491cb90fd2cc43cb12286b0048a000a6a5561a749a695231a348a6bc128a506027c18caf07771c135b903f6cc3d38b0cadf4233770669d4a9c9220523c7f4841392045a47b0b09cc902772520038f314b266a8bc06b,
0xa4d34a918d1a4535e0945283095e0eed987a6ee1c84f831afe3a2dc81f4f80c9be8464f646a408904f25153a9192ec054b99482ea509399204ee4a4bc881001c798a5933545c03806b04e3792388b48a56121989aa01f01b00c0723f6250ca07a5b49e00b632668a19682825993d0324fa23ec70274f28489f8bc276072cb8da,
0xb5305f2fc9b5c21f2e186d80062963cd68700db5f84fa7b1e002c9e85c276116230970785080035d6a4c7ca113e280d5da334e28414d21a144825252399c48a60eab959a9e66eada130700301b8b547e45a2d89927402c9e888000d5daeb5263e5089f14068cd381e14211f63813b5305f2d06a4bf2266b0048a000a6a5561a7,
0xa154ea41d3b92a55e341a4007358024d580a34a918d1a45352ab0d3a4d35e094bc881000291bb314b1f2d43806d0c8509a785668e0525d927966456df0f2b6c33dc105d6f405ca096527e592430698fc03cb80152ea278b98b42862fa400cb61e3c18f32fb0a4a0bb91a2f2205be01fb700c5ab008984049ae00d9900f53e88f,
0x9a348a6a5561a749a6bc12800148dd98a58f96b64c380b41ee0e00603d22f1605c0370f88fd9813a0175444593d2c49194235505050cb39412ca4fcb24c118c5c00adc412a5cc5a3880d1200659752c25dca2d901b1614a52780649ec7827d11ed4c17b7c03f2fc9b5b8062278028a12737087cb861b75fc3271f04001c6b273,
0xd8f96a19071009186c38bf17602a5e4721750e71e81f1730cc5c41fa7520e9dc950006edc7ac78711e0280a19672825949f9644fa23dae00d6aa0a1a982f69a039a381468a12e6408d9823565f9139721fa598879624505000513e1bae682e7220924a8192e009c350060da190bc881e3e080038d669001cd6009356028d2a46,
0x9282ee468ba8854f40c89f8bc276072459014fa23dab0086b627dc38f96a60bda680e68e051a284b9842da63924b864e65f9139721fa598879624505000513e132e38267161a93ca850d401ac98b40da191a4007358024d580a35e094d1a4534a918d3a4d352ab139a154ea41d3b92a2f2204388f0e3e080038d6000291bb314,
0xa4634e934d4aac4e68553b92a8fc03c3883f4ea41e5783bb661e8000a4b1e5c5bb3140c800c8483420e20e1604484c2480100100a0b29302d420ae88780021a58c0481be3e0800000661cc7990326652429918a11bc91c45a452b090cc4d500f80d8060391fb1286503d1144f005c512d850cb417202a50458171142c8d98d85,
0xc180e8418019090690b02243050c00800805152c8c50b2c216434b190b4840240db28054c9c15b2103cc7c2db19052c3c3b9aa0126b417b5211e9f01927b2509e4665840ce1a8034c811a1b40bdcd05cdf00fb7b19ee455e5b81a931c924c11ab2fc89cb90fd6dc850a000a43c0009f045c7c104b50c801c6b1af04a68d229a5,
0xd2f12d49c1600400200c71b221691f807c9503201c0171f0080240d8001485c438315356c398f3261682a90881141e41a8e0130040059402a00a2a66408d21690ae682e6420798c829722af2608d59721f85000513e04a6181d00e00b8f80401206c000a42e2c54d5b0e64cc885a10f422155078c4a524969098f84826a0e03c,
0x8cf4220b5c105d6f405e9382c0d8018020010d6090018e37200b99101db981ba6101213c0145092498c0ad930b48fc03e4306992a06403802e3e0100481b000290b887062a6ad8731e168018368170d6091bd8cf7200badb915b981ba5904813c015891121423568d0a298007906234640ae88484d216639079cb4220b6159c2,
0x8101400144f8de63e16e5f8d60e20fd3a9070006aec7971148190561ad1cb2b83bb0e168c50054b4044000d59710e02918f09f1bc018368db0d6091c38f97200bae1936b981b84f00514244e4a8190e20fd3a907000292c797197e3591a20f2a28345110907348d0b51b22505c2731b318c4c244bb24f2cc8a90b4536f8795b6,
0x8660e02d0368db2862fab403665842c0481b61e1de5781014a17b8f80471409ae304c72843ae813e4ee4a9bb07a0006acb809f35963ed9b861bc3a2bf0724f82cc350062f2205bb07a5623a4001acb661b0380b4158278029ad1ca284080001492bc081aab640ed5705e95c0c0001ab14a17832315168ddc0b30f0ef6cc21caf,
0xb374f848645b362f0055c30de2ea434d500991e50cd7a1734a181c50263461d8d485934e16a578ac9900f6e304c98404a5a02213c24cbb9602e6198b883f4ea41d3b92a6ec1e8001acb1f6cc388de0165059a93f6684f53c13b667195444566640d80603950e0f4bfb613a8d48cf17802a5d486c8a33b264b748f2865dcb0173,
0xd8fb661b4049a955869d269a548c68d229af42e294184af020001bb8700da5dcd6009354040933282a4c546010d455254801073752045221125ce44ff38b266de09937d26332488cc314d2c0609ae012290081a90e269c381a50de68c3690f001c7c10800358ddc3806d2ee024d54af0200425707714a1780030f3561dc47b53,
0x89497092d0882da4e0b00200100638d9101d62802a6403d98404a5a02200e00b8f80401206d8787763e1bc001ab2ee1b44f87026d7087c89e00ae18628a122722895cbe0b62942f0003565dc36b1f0de040d58770103898703ae3e084bb0152ea1ccb98582e215e3d0f6afe3a13e0b30d82d0bc8810e2379588e96ec1e8001ac,
0x8299721f99382b98e4919081e9823545000513e1c05285e63e1bc03802e3e0100481b61e1dc001ab2ee1b5a921014c0f20e98f20c00e900c42120d1070aa8581108780021a58c0481be3e01085a4261e1dc001ab63000d083291480b50824ca4e0b38f80401206d878770006ad8f32064c428028710a2e04284840eb6f431318,
0xdcc11ae44464c90552544232914966411b5d1104f00593f1784ec0e141160d5825592332e28135c616d23c56cc303ac8d5d14317cd147fd81258de475db5212d6c6bd97322e3c7d5cb2780f4b6b4d0a962424b810a16f491b470c360c5737b19f6dc8527c0649e4a2a772889d48ca7b2341c4bf273230008008050e242d21319,
0x94317c434b1b451ff604963791d76d484b551016443438912b7149d03d2dad342a589092e04285bd246d1c30d8315cdec67db72149f01927928a9dca22752329ec8d0712fc9cc8c0020020143890b484c6414cb90fcc9c15cc7248c840f4c11aa2800289f0e02942f31f0de01c0171f0080240db0f0ee000d59770da8443782e,
0xb0f0ee000d5a102ee284380dbb1c1adc38f96a429ae19394221bc5000513e1c05285e4f80c93c9454ee5113a9194f64683897e61e1dd399180006acbb86d0de232cc8237200b9ae8a0b98234a088227e1e66482a92a211a4040652112c20cb85a0d1be01f21000edc0d420e26a5a80a9022421292562a04e94055a3a04487800,
0x822690102c20676f807edc0316a03eec60fc7083cee01346ac12ac906a71409ae304c13c0145087014a178350060da1bd3e0324f25153b9444ea4653d91a0e25f9878774e6460001ab4205dd900a60180dc5a83923916c4cc50130001ab83c6984ec38aba6440759382b64207a6113598e492608d5e3e010350060da1bc3897e,
0x9400164f4443470c360c69b7b19f6dc8ac7e1cd2c82435b1aec48275971b50581cb8f1f442001dcb27641c4d49215131815c25300c995d10f00050c5f10d2c642d1480400200c71b2203a01c0171f0080240db5c04766020b9005d7303713f0f24ec38b4d0a96244ec840eac604a4b84973201ecc2024e045e83d030c50054b4,
0x89d07a061ae0239081d5ab04a6a03eda4040b301058c094b241aac60fcb0819dc802e97092dc50267083cdbe01f628029c08bdb981ba6403db8c13261012b804d2dc0319680884f0051421c0350064f80c83686f4f64683897e4f25153b9444ea4653991814a178a18be61e1dc001ab4205dc382010700301b9038bc9d6268f4,
0x86cb30c80508a602a5e4721710af1e81f37702d6cc218a000a27c18db903e5d4449730ccdf44a07000c000521766929d93c06c0d42500a9793ac5c452c810f65cc331754c61c0030002ecd253b2786fa1a83609408f1803613c0160d8061411040e41ab551016446cb8912b714634c003d2305d32014c4ec3893f0f2d342a589,
0xdcc0dd3201ecc20256e018cb404450c5f56806ccb085809036c3c3bf1f0085dc382773409e4cf8003568403659813e0d87217802b1e81f1751125cc3307000c5c55e06b082e40175cc11b3241532914800800805498c9c15b19052ddc0b4c72492e43f5b308601c0100903642d14b0f0efc7c021770e09dcd027933e000d5a10,
0x800356840360a1148054bc8e42e6370ba95a8f40fa4a8bb908420001766ece01c89700e22980f32014d3046a8a000a27c1b0a50bc000d5a100d96601b16c27ece89da528a0ce632a8806c0301ca87698ce01e97f6c2750bc0152e2a264c96e908420b98660e0019c08500d6106de8622ea98dca10e7200ba5c24b6f807ee813e,
0x8c29182be450852e8054b98fe4ee4a53992091c196c90bf0d4018bc8810e2298b8abc7200bae608d9920a9c5026652292e30b60040066181d00a93191aba71e3e99382b7122559081e70e3e5c08506320a5bb816b964f263924b8a4ea608d5b864e6de9239721fad984300e0080481b2168a587877e3e010bb8704ea1f6cc036,
0xc951772108407000c1ac603810a16f43139005d2e125dcc0dd3201ecc20252d01109e00a284522750fb6601b0a50bcc3c3b9770e0000d5a100d80d80a9791025d44f1731fc1c45d9710332002348e0cb2501237c03f6e018b8a04d7182639005d730370002ec27c358c01a92d46edb903f65c6d5911b363c80b7d4c69e4b0c92,
0xcc807b308094b404401c0100903642d14b0f0efc7c021770e01b01b0003568404f81d300c840f424135304631060077104a9091e2e202920c4652305790f00084c0d10d2c642d1486c06c010008031c6c880ecc2024c50054b404401c0171f0080240db0f0ee000d5a1013e5d4520234f8485ae9a12f0054b98dc2ea568b883f,
0x83619c5e44097101e1c41f47f02f1ec7537b19eddc0b5b72156cc218a000a27c0e86c06c5dc380a50bc000d5a1003a8d10795141a28884839a4685a8d91282e1398d98c6261225d927966456df0f2b6c33dc105d6f405e430698fc03cb80152ea290bc8810e2420b989c90a145c0850008006de86200638e5c24b6440758a00a,
0x82a652112168346f807c84003b703508389a96a02a1292562a04c0100100a0b085a426420798f85b6320a6608d597e44e5c87e00e0088780021a58c0481b61e1df8f804a3a0469302da501550801d0006ac5082a4c69e4b097402a1b4671791021c4533810a16f49197357addc0b5b3086dfc77dbb23e5c55e000142df5c8976,
0xb841e77009a3551016446cc8c174e244adc518d3000f32010c01000803026c50054b404547408807005c7c020090374a02aa1003ad20205840ce1a80306d0dedf00fdb8062278028a10542942f27c0649e4a2a772889d48ca7b2341c4bf30f0ee9cc8c0003565dc8487008c1a8034811201b4378712fc5d81b39005d73046cc9,
0x94269e555a3861b1680ec18d37063c9bd8cfb7e49edb91590c7065d18c8fc39a590486344dd8904e83c62e0b0392862f9a986bb1e4064512b70e3e6e193697c16d8f02ca4c0b5ae023b30105c802eb981b89f8bc6b635ecb8da9242a1c78fab964ee6302b64c25a970b72822081e8186ac12ac906a71409ae304c6a03eec60fc,
0x8a89182e83686f4f64683897e4f25153b9444ea4653991821e000a18be21a58dbe01fb700c5c20f3b804d1c5026b8c131c802eb981b885891830689c4895b8a31a6001e64021a9405571e3eae593b98c0ad930960080040181362802a5a022a3a04403802e3e0100481b61e1de970b74200744f0051420a85285e0006acbb86f,
0xd1d0228400e807005c7c02009036278028a10542942f03d14e50c5f30f0ee000d59076ba9f49f1406ae1c03646108e0d80613c0160e41a93b0e2d342a58913b2103ab1809f0701e106006424381411044fc5e03d030d407db48080d582535c0476307e5840cf6483538117b66020b5b1aed54405971b56446c86a00c9f019492,
0xd81258001c43196f0e01aea7d07912628c5947c1b45206c8c211c1b00c27802c1c835276071aa88069a151a28ffb221a2c4849b024b0360944f2332c21964ee4a5a40abb24611c4895b8a31a6001e64021a940550d6300bb86f6f23aeda91096068d8815b828381c0850b7a18a5c02963013e0e03c0080040181362802a5a022,
0xd280aa1ac601770dede475db52212c0d1b102b7050703810a16f4314b8052c6027c1c07801000803026c50054b404547408a1003a01c0171f0080240db0f0ee278028a10542942f2750fb6607a80035641daea7d27c5001c05348a3e12394b48648920904aba656aa957ac82e41b00c072479aa88069a151a28ffb221a2c4849,
0x8c7000c7d88b446a4504520152f2684b98dc2ea568b883f92a2ee421087200bae606e13c0145082a14a178bb86f0006adc035d4e81c4380152f2684b98dc2e20fe4a8bb2ea98c380060da2911f9168b02e2280988904753ca8527402ec984a27a0e1ab87007a29ca18be6f807edc0317200bae606e712256e28c698007990086,
0x82d712256e28c698007990086a50155c78fab964ee6302b64c25a970b70d6300bb86f6f23aeda91096068d8815b828381c0850b7a18a5c02963013e0e03c0080040181362802a5a022a3a0450801d00e00b8f80401206d8787713c0145082a14a178001ab20ed753e81e0180dd9e0396775310c55a3389182103d12f158cbc47,
0x82eb981b84f0051420a85285e2ee1bc001ab7005e0b8071070484380810009f0bc8350a69159f24729758d9ed552ae90ca60360180f44ba4128e8fca345e501140c44470f04f81c03906a5045235b1aed54403530d6d342a3451ff65cc8d910d163c6dd890936049606c00c1c4382750fb6607ab871f370c9b4be0b6c7816526,
0x80100604d8a00a96808a8e81142007403802e3e0100481b61e1dc4f0051420a85285e0006ac83a7c06a270b901590a144baa320d801838838426069068a2a364bc0200100604d8a00a96808a8e81142007403802e3e0100481b61e1dc358c02ee1bc4f0051420a85285e0006adc01782e00e00a9731b85d4ad49517721084390,
0xd1d0228400e807005c7c02009036c3c3b89e00a284150a50bd66411b5d03c9f01a80035641c3803868365cc8a760649d4a706c00c9ed08a793481c5a058f0c89cca6c7d67e5c01c17906ac781652605ae3c7d5cb27731815b2612d4b85b86b1805dc37b791d76d4884b0346c40adc141c0e04285bd0c52e014b1809f0701e004,
0xb810a16f4314b8052c6027c1c0793201eb9005d730373871f370c9b4be0b6c781600400200c09b140152d01151d02201c0171f0080240db0f0ef49816a1003a278028a10542942f1770de000d590703c0664a08c2e00e0360062f2205c802eb981b8358c02ee1bdc0850b7a18a5c02963013e0e03c0080040181362802a5a022,
0xc8a33b2545dc8f2873080938a04d7182639005d730373871f370c9b4be0b6c781600400200c09b140152d01151d02201c0171f0080240db0f0ef49816a1003a278028a10542942f1770de000d58710521b6c706bb64059a919e6ec298bc0152e2a24ba8892e619a4519d908420380384f267d3b9a035a036cc8236ba0793e035,
0x9159641218904e82c0e48400320e078358c02ee1bdc78fab964ee6302b216245930968306880200100604d8a00a9680884f0051420a9068a2a5c2de8e811a364bd0801d21a58c0481b4260688780000e0098787714a17b8f8040006ac0206db6405ac706b35a021bb03e6a46793e1216aed0e3d8e42f0054b98dc2ea434b8b42,
0x8e2012939870be0785ab8fa7e00050c0f00b27a220a088207a22a2896c000d75a4b46698d509d13e2840740d377014002bf0708f46b005009352ab0d3a4d34a918d1a4535e0945283095e910d58040006b1bb01a1681b47b5b202c0003857e8f46b1bb80a02a5c4079732051fc0bc930c65d51906c00c5e440871052dec67db7,
0x9769266b5a4b576bad30148bc27c0749d81c6b627daa82868a12e6392498235658914286078001ad68cd25abb5d6982841581fb70351be8361400144f822000e44bb0a49680a85737b19e1b0035b722a1ac6009e00a28443cb2029608308a50612bc728000e09f4bb1ad68e0a4b613b08b1404544612e50c0f0006984f81e825,
0x83819c2800286c00c27c1e86b08332406d990465e4408a50612bc728000e05c1c8a7d2ec6b5ae0360a2e042806c00d6f43106b180278028a10fc0003817690a2925c83512ae20345c518d640404c0050d500e93b0e20f41293f178d6c4fcc72777287d38e0c61b00306b180278028a1056294184af1cad1c1494303c0003827d,
0x9730705e440d7f1d0000381707229f4bb02904ce2c5fdc616d64c254c3010d5c14b8912ad34075c52752e43f0000e05c13e9769266b5aeb491421205fb8a04ce244adc616d7149d0a000a27c0959309530c04357052d701b34d01d2e41ab4800f2d0150a50612bc729ac015248814841391ec2c57f1d0000381707229f4bb173,
0x83c0040201c00c0726501b9038a4d1a269dd000d241e34e27e120795bf24ee0901cba0ad628aa8004fa6b44f86b90ed3c1c0286a8d16608c6b20d12e20950009f4d689f0d6e241b050700126de862b101525c00e6980a4360066ac020358c09840484f005142121a40079680a8528306b80da578e535802a490c28f61ccba015,
0xb4d0b633edb9156f434e59014b04185a314227e121a7838282209aa880b22366460ba6402198f02c90c7063f0e6a501569302d6344dd8904e4201360f18b82c0e4840032167248383c41e3120e84fa425e00200121a58c0380221e0038f82169001e5a0226ac022610126b80366403d7120d8a181e0009f4bbb5235a27c35b18,
0xb15004c601c003216324869f92123b8838748423220e1f88322c8040380068a01e8186321d58e21a6442b59408462809e4289d91086647065928090350060da125c0850b7a18ac405497003887800e3e084bb02969001e5a0226a023a5e0b17083cee013471409ae304cb24611ab008984048d58040001c0b83914fad48d689f,
0x8380180e506837207158cbc4d1e8001a9349078504368cfb6e455bd0d3964052c10610009f4d689f0d71fda3864280020b1c262820038f32321a1780190b192434fc9091dc41c3a421191070fc4191640201c10f001c7c10b1c4352210cb841e77009a03d030d58044c2024d2003cb4044d40474bc1620013e9776a46b44f86b,
0xd820c20013e9ad13e1b5a386127e914c1a4729690c9155b427555308380180dc3646108e4f0059410dac601c13b0e24fc3c8034500f40c32215aca04231404f23832c9404843c0071f0425d814b4800f2d01135011d2f058b8a04d7182635c01b3201ed92308d58044c2024d342d94303c6ac020000e05c1c8a7d6a46b44f86b,
0x93a6b627e6392471e3eae593c286078000704fa5dda91ad142d75ab85b0ded1c3086c00c1ac1c34d0b6d7006b56010d2003cc807b308094b4044000381707229f5a91ad13e0e03c13e04b1184b83c0de001a4b576bad49a63460de02c9e8882821b49d87127e1e4a181e000d49a4b576bad31a303c0de33edb9156f42ba59014,
0x80400306448d1d02200d1410a1428415d009036ca04db27150c845d31f256c3c73b141215905cc930c72342948b18b1ec754801960d80606c00c0e50686b0ce91821322161158cbb7c03e50051db81a80f412d850812d40393f178d241580700443c0071f042ddc0b5b3086d1c0a4b310ed34074b90fce1c7cdc3272e244adc5,
0x87d4f2692c788fb2612ac28400009f6ccb526acd213b1ad0c20b002001a4c0b4018e3420ae80481b00e009938a86422e98f92b61e39d910ade3e0dd8a0902ec0a4ba8852e203e400cb7205724986391a14a458c58fe05e3d8ea91c664360064ea1f539a1b0d61a80027db329e2c95844ecdd9bd386710e39c5b7d2e41c0309a2,
0x86e2f00544f0932e6198ba8892e20fcbb960b64059bb01a000d753a2784ec6b03883f1c402461f1f042c381d17602a5e4cf47a07c5d44497107f228ce8700c25cd5eb7c03ee281338f1f4e244ab871f2dfc77b7b19eddc0b5b81a97185b5cb2797149d5c32736ec8fdb72156cc218a000a27c090a50612d403cc30112bc72a75,
0x95cb9a0b80057e6bb665a45840e0e40330152eaa28b98dc92ad1c350060da571c88292f22040027db321c0b81760c23898703a0120438f8372ec0a4ba8732e6160b88577205723d00a0d80183883f0d61c9bb01a35a186bf8e84ea1f6cc0f54f2692c788f4e686ec28403560100027d6bad49ab3484ec0fc5db9005d250d0dcc,
0xa1b4ea9d2c28400009f43806d690dd81b98e856708850a9000c8193008645c780287705801000d2605a00c71a1057401c010090360038f30e63cc81933156461c01fb570b6d4c17cbf2269dd46587516d2d05cb72360013e8706906b4509776ba0fc028a11a82942fcb500f6e40f9ac034df433b770e41a8032b169027c3706d,
0x80903601c01314120c9c54321174c7c95b0f1cfc7c1b97619c5d442a793489dd4617101f2006597357b24c31c8d0a522c62d8f11f61d45c7f02edf00fb8f1f4e244ab871f2d4c17b7f1ded2d05b7b19f6e06a5cb2797149d5c32732fc89dbb23f2dc8ddb72142800289f044294184b500f2bc1dc7b1d46b00d5b30f45e440a73,
0x9ab008000381702ee0243681000a27c110a50bf2d4039ac0200207130e075c7c1097602a5d4399730b05c42bab11d228421c7a1ed6c80b37606f5fc741791026ac020004fa1c036b4806e8d0848342162450881141e419069f68581120c138a3804e981f7004004028776461c194084928231c802eb982366480db3208dae83f,
0x8c82123b8838746442b58e21a8322ca470659108658a240714099c20f36f807ee304cb804d2dc03121e0038f82161c06c001770121adbb09f07e3e6e193670c36e5f02fb1c1ada90387200bae606e13c01452a4155e6a8508436f8d24d6010b6405ac21966ec3a9a40374f80c93a9194f25153b9444f6469399188f439d8701b,
0x8896ac209a982f97e44c5000513e0fc5283095e0ecd601ab661e9bb8720d401836810afe3a13e0324ea4653c9454ee5113d91a4e6460000702e05dc0481005d73046b9108332406d990466b00d3770e55fc740004fa1ac50b5c11209ae30b67161aa61808b26128d601a6ee1cabf8e80009f4358a16ac2086490a0064342f421,
0x80800a8418c05b07305c27108006c4d0e10713553ccdc253000e0063211740dc81c8d1b29182144d1e964040140016d500e93b0e24fc3c90f001c7c1093d11050c0f0002ee9f48606b710d25abb5d078014853466980742db5305ed7044b561052fc89a7c0649d48ca7928a9dca227b2349cc8c0000e05dcd686b1420fc2db5c,
0x83db8c132610129782c6dc0319680884f0051420fc0380221e0008696314a0c2578e535802a3d83a61e38804810e3e086bf8e84f80c93a9194f25153b9444f6469399180001c0b81770d6074285bd0c4e004ecb801d6202a0004fa6b43589f90ad34390032121348383c41e3120e84fa425e08780021a58c85a2961e3880071e,
0x9180d80183581d0001c0b817713e0d9a552b30309c41a0e46841801a0d1444241cd1b22505c273131cd1fc3234603ad34394840eac602d90b45284416d27058c7c95c8b202e1c7c80400370c9b0031c60f40c4be05f63835b2215ac504835207123832c8008ce401735c01ae2813356010d404737c03ed2003b8906d730374c8,
0x83492823084003b3208c8389a6ba2821292562a04e94055a3a04487800e3e084a181e0005dd3e90c0dad25a2346698d519013e28000dc890a4220fc5bd2f12c8402d800e3c0218c32600a0e07cdc326ce186dcbe05f63835b52070e40175cc0dc6b00547b074c3c71009021c7c10d7f1d09f0192752329e4a2a772889ec8d273,
0xcc11aac845d48d0a4e244adc52744fc3c9410da0f4b6b4d01d2e43f3470292cc43b5305f2fc898020020141c32715124c31b8f1f572c9e3190eb21428b810a16f491807005c7c108002ee9f4041ad0dad2450b9121408c1e41d31e41801d201884241a20e1550b02210f000434b1800e3c0218c0032148419484c088ca04242d,
0xd7f1d09f0190070049ec8d27928a9dca22752329cc8c71f042000381702ee04006b5d1eb32046d992b9734173910460013e80835a1b5a48a12ee428118b7a5e9c5082298546380071e61cc980190b07e09ae30b671666661808b26129ab82b6b808ecc08c92a2119484c91e2b591aba4220fc8696361e389a284b962451aa828,
0x89f69e159ae00d6ac021a680e98e4ee5d9279900f6610129720d44f00514a0c2578e5286078000702ec28242940b7f72cd682302a5d5451731b8000bc1702ed2500e8232160fc0100100a0e1938a86321d64986390a145c78fa702142e593cb7a48c5000513e0d9a40370d80183581d14a0c2578e535802a3d83a61e38804810,
0x881286078000702e0020368370180dc5a8391ef16c4cc58170001ab83c6a84ec1b023b943eadf0f271c18dc105d28259a4910290c700b90152ea568508ce3580d53e8297204024a01d2ee040bc8810001c0b806d90a08c74db202cac059b76034000bc27c3580d4060370d80e4ca46108f148c993c0164ec3883d04a4fc5e35b,
0x83d030c3c7100700531c9dcc118d2fc9b314251c7c6fdca1f57104adc21f29e81938e0c6e202938618b61065a792c29dcafa752bc9ccab49218523057c8a10b2044f17402a5cc4e485046d7006b56010d404737c03f3201ecc20252f058db8062d200389e00b2d0150a50612bc729ac06a9f414b902002846749403a5dc08179,
0x8372ee040a181e0001c0b800835a5009f3570548453d032b1e4053c9614ee57d39956914214000700d6e193e27463e5d41c0aa42204507906a3804c8583f004004028776461c193b4b642a358f99c65026d2313f486a0922983ac6a06ae987ac860aada130700301b86c8c211c9e00b2760d89f8bc2821b5ad89f6aa0a1a982f,
0xb13438c5045f1f0fe9189fa452b15403e34800e9d43ecb405566020a433c4e401754f69b55da655e3317304683601932406a7d1120e47eb5d111148c9c4a1944f00593b0385e440b450972c48a3470292cc43b810a16f491b4f0ad2ec983871f370c9cb8f1f572c9e03d04ad34074b90fc280028a50612bc7289f1801a80306d,
0x895b8a4e9c78fab964f05000514a0c2578e513e300350060da0dcbb810356010000702e0020d6b5604e0c93ca124f666acb8dab122753b9544e653e49102908270b90152ea0e18f02c63013e9302d8380f10823420c00d0795121670d068a22120e691a1683e4de8d91282e1380200100638c8696321e000038026444158da1d,
0x80e6fe3bdbb81698e4925f9139721fadd91fb6610c5000514a0c2578e52f22044f8c00d4018368372ee040000702e0020d68270e0c5013b0f1c4c890732769cc850f71f1be9e8195971b56446cb1f0709e4b0a752bd2486148c15e5d00a9731fc9dc94a7324123832d920d4e28135c616c9f4414c30105e440b871f370c9cb89,
0x86b181730374c807b308095c02692d0111791025dc0803d2d2020139ac05450c0f0000e05c04f8232001b05a3910536c80b27c06add80d49403a5dc08179102000381703580a80b5b3168dd80d1ad04e1b41b8000e05c00402702a5d44f17357b2002337c03f6e06a4b500ed243683d04a5001513f178d5813b5b13ed4c17b4d,
0x9a627802d9185e8586949f8bc2760d8a086d21800dad89f6aa0a1a982f21632484b5120ed408780098e4ee608c697e4da108c8e3e37ee50fab88256e10f9638d3d3d03271c18dc405270c316c62654f25853b95f4ea5793995692430a460af91421644a662e8054b989c90a08d3e8290d8019c802e6b8035ab0087083cda4007,
0x8ce1400144f82314a0c2578e53580a8bb8102f2204000702e09f2cc82934a43001c2d34c43d4810b51e4254710741eca0aec224209e81931f0709e4b0a772be9ccab00804ee1c7cdc32721a80306d19c2800289f046294184af1ca6b0151770205e440a750fa000381704f9664ba8293040e006565136919a946108e0dc70b29,
0xcc216d2d06a5c704d6e40fb8b0cadf55ec8f1fcddc0b5b3086d1c0a4b310edfc77dbb23ed34074b90fc000d68a10d6d74b9837006425ab10d34a42d0f90734f069aac2d34c43c003176a8ca0aef1f1be9e81927942565c6d5876a69dcaa27329f248814824b65c80a9750529d43e80804edfc77dbb23ee3c7d5cb2781a80306d,
0x85e6ae0ac8600369001c87a90216a3c84a8e20e83e5a0d4e3e37e11210b7207d3d03263e0e1bea634ea578ba0152e60ddae00d990236e682e7221053c99f4ee68139b57b320a40402768e0525988769a03a5c87e70e3e6e19390d4018368ce1400144f82314a0c2578e53580a8bb8102f2204000702e09f01302b6ac021a4007,
0x8666921becc0f56ac20abf8e868e0525988769a03a5c87e6a60be5f9136b80366408d1400144f86e14a0c25783bb661eae682e7220924a819358069bb8338f615cb80100001c035a7d0463d5ae089b321853e0260d4018368ce1400144f82314a0c2578e53580a8bb8102f2204000702e00401338b0d57185b59341d30c04323,
0xa460a69147c55d32ad54144c11ab1605c23f22c9048256417290c915552ae0d80603923d1208eb450972c48a4501304e80593d1100f412b4d01d2e43f35c01b32046b470292cc438a000a27c375cd05ce4412495032294184af0776cc3d1ac034ddc19c7b0ae4fcb21412ca9f4119791025c00814303c0003806b69009820584,
0x87e96621e589141400145283013e1ba5783bb9a0b8d601ab661e9c88246ee0ccbc8818f615e4a8192e0040a181e0001c035823006425ac90d34a42d0f90734f05148c2d34c00194b1021c0241485542016e9488600800403802001c798c320004020139284f452ac20676f807d8aa64b70352a8b5896a01d3994d4ea53a260cd,
0xf1e010ca4853150060905510b12284408a0f20d0609c51c02600813809052c505034804c43c0032151ac64a5b11430ca04df1f0fe91829a412089147c2432455905cd5d32b554abd4d6b40d80603923c8fc8b4581711404c44823a4e80593d1100f4129412ca4fcb227d046d7006b55050d3407347028d1425cc811b3046acb9,
0xc7b0ae5c0080000e06b00535d8c4d709d00b06c0309e88807266da38146bcd6e599159944f44f00514a0c2578e5142428a181e0016dea7b5d2804f81e1ad04c1884f005b781425c00e14a17dc004935802ac4054afe3a23d85714242adb0cf6f405c360060d608e3f00f2e00400007069aac13e82515484408a0f20d47009800,
0x84e82c0e49f84821000c1e81820e3820a95b008004018246a023a5e0b168e0525991569e15a5d927b7c3c9c105d90c1a5ae00d9900f5ab008984049a40079680884f00514a0c2578e514242adb0cf6f405c360060d608e3f00f2e0040d600a00e0088780021a58f8f87f0001c123808652429883150483a2bf00a4f80d4bc881,
0xb4f0ad2ec93dbe1e4e082ec860d2d7006cc807ad58044c202443c0010d2c7c7c3f8370f85041534800f2d01109e00a294184af1ca284855b619ede80b86c00c1ac11c7e01e5c0081ac01450c0f0000e091c043292155401e02b0180e52e03d12f1347a44718e0dc3e000693540a082a2071347a036018500130393375390e312,
0xb7a02e1b00306b0471f8079700206b0052412095914914303c00038247010ca48531004800c8483420e20e1604484c248010276428798c99a4f40c93c8d84ee346c8868b12125c4895702142e28c6b7a189911059800a13e82597003aaf2206a80d9a60718b62649d00b0700309f84827a2213994d4ea5395892d68e05259915,
0xcc807ad58044c2024d2003cb4044278028a50612bc728a12156d867b7a02e1b00306b0471f8079700206b00514303c00038240622908a001c0164ec2293f3be4f4ef44612e50c0f000480908a003d05602c9f87827645c9e9de88c25c1e02b2820aaa888b62a0911fb5fa9ad79a40079680884f00514a0c2578e514242adb0cf,
0xcaf1ca284855b619ede80b86c00c1ac11c7e01e5c0081ac01400038247480c441a0324f23613b8d14f6d82c8868b12126c092c712255c08506f23aee28c6b7a18ada9109800a13e82597003a5804b6a80d9a60716880709d00b27e1209e88807a0ad3994d4ea5395892d68e0525991569e15a5d927b7c3c9c105d90c1a5ae00d,
0x8cf6f405c360060d608e3f00f2e0040d600a00e009878e2e3e1fca181e0001c1238086520901583c01890db18392b3568ce55643ac781631a26e001a724748107e938362800141600100a6880193800001804418a38c541a8d697c0bec706b6a41b41ea5d4f8594a001c48ad8921b61a98860bc88169001e5a02213c01452830,
0x82c1331691013a0160e00613f0904f44403d05690db35536cb57c82b176c8c8c49002002014161410540dc3e551116c541ad2605b47d1bd1d02284114c27507078e1c191224281231106890482564524d1c0a4b322ad3c2b4bb24f6f8793820bb21834b5c01b3201eb560113080934800f2d01109e00a294184af1ca284855b6,
0xd5111753d2f315026c4db3d1d02346c97a7329a9d4a72b125ad7006cc807ad58044c2024d2003cb40449ecaed98118e40175cc0dc278028a50612bc729ac014284855b619ede80bc7e01e1b00306b0472540c97002090d4b5651360003824765000d0881152a00800d3052801549a104530b10f807004c3c71000e3c0219410b,
0xdb619ede80b86c00c1ac11c7e01e5c0081ac014905b455f20ac8c16a1102242c16329049c7c3f8000e091c0400321204c2690800683cc09071074a8ee42612443c0010d2c60038f00821400d0832305a0c93c8d84ee346c8868b12125c4895702142e28c6b7a18a600284fa0965c00e6a80d9a60712745ac1e82b2820a920949,
0xcc807a278028a50612bc728a12156d867b7a02e1b00306b0471f8079700206b00510b058ca41271f0fe50c0f0000e091c040030220301e82b072564a082aaac876a888b6349b98a813a445468e90641c1360f18b69e15a5d927b7c3c9c105d90c1a5a400796808921a9606e2e6b289b6b80366403d13c0145283095e3945090a,
0x800e3e1fc0007048e020008d697c0bec706b6a42c13e16528002c9d8998b48801c00c27e1209e88807a0618a10f41ea5e98a9585869e0c07420c00c84813abe4159182d422046182862f2205a808e9782c5a3814966455a785697649edf0f2704176430696ac0226101269001e5a02221e0008696365842c1b8b9aca26dae00d,
0x9700206b00524700250c0f0000e00240109bac82e59482906c03188834072431209d2a949a58701b07a5a40400121e0038f87f6b80366403d13c0145283095e3945090ab6c33dbd0170d8018358238fc03cb80103580280007048e0040190909a41cd3a1152883d4bc2d5274c5b480400200c0890b058ca41210d2c601c0110f,
0x959b8a31ade862070032600284fa0965c00e06e2d5209496a80d9a60718b6266a782627402ca084227e1209e88807a5a53994d4ea5395892d68e0525991569e15a5d927b7c3c9c105d90c1a6cc08c7200bae606e92a065ae00d9900f5ab008984049a40079680884f00514a0c2578e514242adb0cf6f405c360060d608e3f00f,
0x927b7c3c9c105d90c1a5ae00d9900f5ab008984049a40079680884f00514a0c2578e514242adb0cf6f405c360060d608e3f00f21a58c048024f4a10bb92692a064b801048e005578d035802b8fb6b286078d58040001c08732907800814b282ba43db527a06505148a791b09dc68b110396443458909290d0a38912ae0428557,
0xa7529c9cca6c9503321834c7e01e5c00803d00650c0f0000e00004bc470060001e8030165046393f0f04f42e13b08a50c0f00088e00c2aa100994a49280204ec850f31933564434589092e244ab810a10904d5c518d6f431106007300144b801c42ca81091a4d501b34c0e24e8059410844fc2413d110d1c0a4b322ad3c2b4bb,
0x849486851c4895702142ab959b8a31ade862070032600284fa0965c00e06e2d5209496a80d9a60718b6266a782627402ca084227e1209e88848e005a40076ac0225a0226b8036cc08c9900f66101269e159a38147200ba5d927966456e606e13c0155892d14a0c2578e53580285090ab7c3cadb0cf704175bd0170d801835823,
0x80513e1bae682e7222ee4a01d14a008380000005d8bc170008388048c361c5f838000001c78bb8030612bc0100014a008729ac002002578020126bd0b9a50c068c3b1a90b269c2d4af1593201ecc20252d01109e1276c80b3760346ac02070000000d600100443c003282bbc7c1027a06401db62791b09dc68b1103964434589,
0x200f8f8012ec000000000425d800000e3e004114b500e27802b491282842186d1ed6c80b57f1d01ac19b7607c9f090a791d89dc76c7b1c85e0021ac002294010700005c4030002ec0000289f0622855e5b903ee40e3b7d0f72540cc8014a29401070000000b880602a5d4399730b11e81f37702d6cc218a0]

def c_P : List Nat := c_P_0

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat : ¬ FormulaSat F :=
  checkW_sound F c_K 11 c_P (by decide +kernel)

theorem lower_3 : ∀ t : ℕ, HasCircuitSize 4 fn3 t → 5 ≤ t :=
  size_of_unsat2 4 4 fn3 rows (by decide) unsat

theorem lower_2 : ∀ t : ℕ, HasCircuitSize 5 fn2 t → 6 ≤ t :=
  essential_drop ⟨1, by decide⟩ true fn2 fn3
    (by decide)
    (rowVec 5 5) (rowVec 5 7) (by decide) (by decide)
    (rowVec 4 0) (rowVec 4 3) (by decide)
    5 lower_3

theorem lower_1 : ∀ t : ℕ, HasCircuitSize 6 fn1 t → 7 ≤ t :=
  essential_drop ⟨0, by decide⟩ true fn1 fn2
    (by decide)
    (rowVec 6 14) (rowVec 6 15) (by decide) (by decide)
    (rowVec 5 0) (rowVec 5 7) (by decide)
    6 lower_2

theorem lower_0 : ∀ t : ℕ, HasCircuitSize 7 fn0 t → 8 ≤ t :=
  essential_drop ⟨0, by decide⟩ false fn0 fn1
    (by decide)
    (rowVec 7 96) (rowVec 7 97) (by decide) (by decide)
    (rowVec 6 0) (rowVec 6 15) (by decide)
    7 lower_1

def wit : PEqualNP.CircuitLowerBounds.Circuit := PEqualNP.CircuitLowerBounds.Circuit.mk [Gate.mk GateOp.or [0, 2], Gate.mk GateOp.and [2, 4], Gate.mk GateOp.and [1, 8], Gate.mk GateOp.and [5, 7], Gate.mk GateOp.or [6, 9], Gate.mk GateOp.and [3, 4], Gate.mk GateOp.or [10, 12], Gate.mk GateOp.and [11, 13]] 14

set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 fn0 8 :=
  ⟨wit, by simp [wit, FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_100107__k8

theorem PEqualNP.Outside.V_meta_100107__k8 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340256303628147473499625903431452983296 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340256303628147473499625903431452983296 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 8 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_100107__k8.upper, PEqualNP.Outside.V_meta_100107__k8.lower_0⟩
