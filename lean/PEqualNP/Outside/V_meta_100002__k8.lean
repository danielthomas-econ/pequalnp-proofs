import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_100002__k8
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

def fn0 (x : Fin 7 → Bool) : Bool := (311925935761687164673266299585349812224 : ℕ).testBit (tableIndex x)
def fn1 (x : Fin 6 → Bool) : Bool := (18410856567155982336 : ℕ).testBit (tableIndex x)
def fn2 (x : Fin 5 → Bool) : Bool := (4169695232 : ℕ).testBit (tableIndex x)
def fn3 (x : Fin 4 → Bool) : Bool := (60032 : ℕ).testBit (tableIndex x)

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
0x1b9ae224800001f44f13b3dcf6002c75f1de774008ae2e5407900000cf00000000b3ad2000000000000335000000000063c0000187600eb5580076b360033f000e66189b4cc008a95e3cb3e0000079000b4c00da498aac00000000009c2a4007b596485ec003680000022743b196f4b12b7242f05c210980e0280b0200202405,
0x1001910037bdeb79de00085800be2f7bd84f00215000000022200000000006f15f002b600214002f48b40000000000006ec0036000002f5001a43707f000000000050ee767df5000f40008e288a122c0000000ad0620fa340000000000cb80037c00001e8bb942b8ebb0000000000cb50421000002aebb6e529abd00000002ec,
0x18680000000002d955c00290005740000000001328dd700e43d00000000002516a2371bc600000372000be150424bd2e4b400c340033b6188cf05300000000001bfa40004280089c00000003f969002fac5c0000000000c17840000096a8000c0302001d7c531a63400000000014b7580000000c7c000014160c992f12749925,
0x1000000000000000001754e40014eac000710000000000a388300067000000000000000001742b00064800000001c000000005c8b00014900000000001bc000029211c40294ec4691745514003750016b00000000000000088400a1cad000000006b0000000000000000021b00000000004140042d0900000000000000000000,
0x1c901d000a300000001f20000000000ce000848000000000000000002540014ac4000000000000000000008b00084400000000000000000124006300000000000000017ac1740082c51a0007c5f000000dc5280baba3b6c91c800000000012990cfa069ff0a1efcab2bcb000000000640011000000000000000000a30db0007d,
0x1ba4002de0233cfd512da0027b9ea799e00089a25ca19c000000000000000502d00000000000d5400000003cc00b3c000017b8e1be000001a80000000000434d57f65000001eed1c0000000b5c000000076d6d0000000000002d600000772b2a06b100282000005bb425b122599d000176000008a60bdd0000000000000a2b13,
0x10029aa6698a5c00000a7000000000000000ce8000000000000420008cf4e0000000000ccc00000000000041c008c800d34000020c2cc00836f00000024f4556000000000023c184a8000000000015f49d20fb8d8000035a00000d780000000db800bcef2000000023e000000035d000008c000bc61fbbc000036d00000baeea,
0x1000006bc0071800d600000000000002024170c0020881000002430a710008f40000000001b10d400384af00000000000db646e800000b52d800002390034c0000043c00000003c400002a7a9800a96a4001100034b000000010e00000353070000000000c20000008f00000000000000043400610000000072dcc735ce0029b,
0x1000000000051f19002c000000001160000000029000000000000000c8000000001614dbfabf00000000002e400000460000000000000000032199c000ab2f8700000000b85fa7e5f800000aa000001794c5785dc00c186e001b0000000003f000006ac0000000c2c00000008c40071400d6400000000000069c00d4c0000000,
0x100303bff10c3cb80000084c000000000000000000000018c00002b8ae40000000000000000052800000000000000000000000cc00000000000000000000000000005800838000000058d62000000619a002c1b280046723c8800000d104a243d6dfb2d1881e06b7800057168740000000002200000000085000000000000000,
0x1a1400901bd4f5d88bc000006900000000002768300000ab57d5f841660006e0000034630eb500000a3c000000000367b54000027ddb000a760a354000029ea2400000000009fb50000027c7cc000000064000abeb074b6b00000824d300000000000301c13400000002ec3b000007f00000000000000000000000c440fc49f6,
0x14e0000000067770002bc0000000000000747080000000654000033732b6a87abe001a000000000b1dbc000000008a502bb4f00000000f80000000000268003a80000154a180000327c9b2566c8ccec0000000000000000000000000000013fb32d100000cd00000000000000035400000000000013eb369f00000615e000000,
0x19fc7864c0000000dd800ddc00001aa00000cf4000000032c5085c00003390000000000c2400000000015a571c0002b769800003320000000000d58000000000159365c100000694000015500341001611740082000d107667b500019713800001b7001528ec453f000acc00d28750e8cc000000000000000001038fc0000000,
0x1000000020f00000b6000003651ecd7000007f80000242000e7000370b6c800000000d2164b4c30e4666e0000c2c7865d88240c400c3800000550c048d8f150000000000430b28e800a440000000001a13fef9001240000000000380665800078800c0400001a2a89ae0012300000000001f1ad8d400754001ea4d0018260400,
0x1000000004a1b025000000028b000004450040800000004c000001642ad48000000028d00000158a022800000005cc00000ba358c400000001710000038caa244000000009e4b0003c14551000007f400000009fa84a00000014e000006b000a20000c85a00000002190000000000000000000000366218dd000000000000218,
0x100000000000025900000002479600000000921c793e5194e523a0000000000000001fb6d9e30000016c000000004423000000000000000002106a400b080000112320de00000000000035700000001a36a00000000000872787e000003a4000005c000000001f0e0002f4000004b1b43400000130000007300000000140b000,
0x14702b6d64a3880d95e5695400002499ca719c0000024c0400601c000024e04c01010000001b95000998000000000265000000000000264000000000098c0000000000000026200000000009840000000000000026000000000000025f00000000009125e000000024597400000000000097000000000000096c000000091a5a,
0x10006446e779d9ca9d674000000031d001b93e400c7000b0c007226c9a8009ae690026800000000000000000000475cfa5a95a52934054f1785f180da6cdb256e01003608035f31c000000000000001eb7a9e962d8a419533bde5334ee624c9622fb00000000000012a751d3745df59d1f2fd1e4d26d44e6e00e6f07800dcd65,
0x10000000000000000000000000000000000000000002e43400000000000000000000000a700000000000000000000000000c0000000000000000d7000bf6fcb6c0000000b7000002dd0000039546ca5367dd37000003193a3149722077002a97998ea8ea179c005160480e05ba000001d95a1209ceaac1000000000000000000,
0x10000000000000000000000000000000000000000000000000000000000006d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d6c0000000,
0x6280000000000000000000000000000000000000000000000000000000000000000000352d47310000000000000000000000000000000000000000000000000000000000000000000000cc00000000]

def c_Kw : List Nat := c_Kw_0

noncomputable def c_K : List Nat := unpack 10 c_Kw

def c_P_0 : List Nat := [
0xa4b4b38a1220007629292c628488001d7a494af8a12200075a920e3628488001d59c64adeed2180056a91d2afbb486000d8a464a9eed2180014691529fbb486003142444a588928b0e03789528006034d0927e2749dc780603a49add92662938dd487086e496ea9257864922892461b48f8752361f48b8852262b486003dda43,
0x9ab03bc78067521c2eace30a348a6c5233c64aaeb5247bb486003c3aa74ac99714244000f2122264c50910003c64aa98f14244000f112a262c50910003c34a698714244000f0129260c50910003bf4a297f14244000ef12825ec50910003bb49e97714244000ee12725cc50910003b749a96f14244000ed52625ac50910003b3,
0xa5655295cd8a4675671851a45778941d9a4bf7690c00787556960129a522868c3b4ae04c2900389f03c2845c9a94d669d355c52c36d85c1af2246b4011ab03bc78067521c2a9d2b1b148ceace30a348aef1283af493eed21800f0eaa52b82695e44c520073440944f810142388d4a6934e9a0d2a67b9e2deda26635e448d6802,
0x91204a6a48c9a712c694439a30ed2b8130a400e2842509f0277088c5c122eab0e42ab4b0aa52baa74acabd371ab03aac5369ad005c78062b34d86bc897521c26c5233ab38c28d22bbb49eee1272b548e003c38e104a69c8b1a510e68c3b4ae04c2900389f03c284b19a938f714b15ba22a6bc891ad0046ac0ef1e019d4870aa7,
0xa12a689641727d2389ece727339a9d4e62773969e4e527f4afe1c708000e15fcbca582389f01717801a9ecb2177237e1c70a7f4ae5ed2b0000e05b8b81722e89c93a2764f1c7d239c856246957a7655a9d5559c95529d153a7335c9c95aa47f7690fc38e1000ac8e4271f0e3840027f4ae9c3c38e10005ed2b26ff0e3840006f,
0x91f21259e0da7c010010018ba21a74e8b92100e00c87800001c7987b170088290620f4b80288492020e47e0ba7b010010018ba21a74885966a2e5940380321e0000071e61ec4c0220a41a96ce8c141100200210601400c5d10d3a042c8f10923b45ce780700643c00000e3cc3d88804416968102114f483d3ca0d4f082d3b800,
0x8040062ea8b96b42008107a5c41a96d05a5a00a2669a25965a5a98f16962c5a1891d6620755870982ec034bca584260488780000e00f8fa474f27293b9cb4ea731399cd2ea2ecb99262e2494b79249329fe450e390448e3f1228f8752bf27e8f41dc350010da9f4bda560de448003770e0de5bdb7f70ee52ce9ca01442c4b907,
0xb0e13001c0190f00145cb580035fc7908c7b2ee59c0086b1c61b43248b2d32205eb1f3aec71414223b30847290c01441c8f9092ce42cec0711c8e14944bd096e1893cbe17829031a0b2db46540a0d50146ceda0f2d947ced06f224eed27ab2391eed21bb849c000d790e4225dc0491f014434ec90723e424b390b3b108ceb808,
0x86f224001bb8707105d4eb8010da190358779104ba3d9260de448003770e0e10b99ce0021b43206b0ef22096c7b24a1bc890006ee1c1c217139a004368640d61de4412c8f649037912000ddc383842de7301727d2389ece727f4afe1c708000e09c93a2764f05e4e580a2165b88492b20e4aa0904c21a4a40200401247c018ba,
0xcc11d05cce717139a5bce63852512f4259793969e4bc2772609d4bba732ed674e53952eb33473b8624f2f85e37e2e92d897b7a2e72c8b93782e32c0b80711c82903180700643c005344b284c0906f2245ed2b2b2391eed21bad490ebd24bb3496eed27bc8488ee1273bc4a0000d7b77e3c8448f8010da398358779185be3d8bb,
0xa130240038f21061c42cec8040063a40480b8607760992b00e00c02899a6896509812001c798732c212760020031d202405c303b904c950070060144cd344b284c09000e3cc39961072ce0288597b212774839dc8623a40100400aa119696a6424c64ca8391a398360010d61dc869298f659c0491fa505e8bb00d2ea75dc4979,
0x86a0021b43248817ac70e95242fd45cb28070061bc890006ee1c1bdb842efc7a09421010829069d300800cbe8052f8000034210114958e1d20021acea06d50f1f4eac9650cc44e8b2a50b0504442f0f01bc890000e0de5c917720e024e882041e74d069d241674109812001c790810d3a07790702001202d0696641647a0996e,
0x92141c081068be00e00d098128264ae1009a41647437912000ddc3837f7085df8f2102120203ba5c00a1318b16861c262411238f41dc350010da192440bd63874a92134a2e4850702041a74d05933012746101328264a80380342604837912000ddc383796f6dfdc23922efc79081073a296c0284c624759870988fc48a3d077,
0x9700e2390520630de448bda56564723dda4375a921d7a4976692ddda4f790911dc24e778941e325576a931d8a4a0006bdbbf1e0ee004359e10da39a409e09184c58aa8864077c0407784a3aa0c09b0de448003770e0df5bfb847105df8f2102121dd2e005098c58b430e13120891c7a0ee1a80086d0c92205eb1c3a54909a517,
0xc8c262c65473203be020ef20e040834b320b23d094bfc1c3c6428051090ee41ce890d3a08448fa1302443c0037c51b2d1463805172e14539351332cf117601a5d4ebb892f33047417339c5c4e696f398e14944bd0965e4e5a792f09dc982752ee9ccbb59d394e54baccd1cee1893cbe178df8ba4b625ede8b9cb22e4de0b8cb0,
0xa934e6a4bc38e10001c0bc92748fc783b9753ae5cce717139a5bce62792f09dc982752ee9ccbb59d394e54bab892f2e1893b85250df8ba37a2e6de0b88711c933473cc11d12f85e4bd0972d897cb22e52c0b837652229031bc8488ef1283bb49eee1273b3496ebd24bad491eed21ab2390002579af23e00435a900da39a42a8f,
0x97002c91d4d24553290d4c24152e8fd4b000490cb6b4169014434c310b30a4244d4253090844e00021cc75909060125a07631e2d32fc19c8a1c77080bbbb49eac8e40002ee1acd589f70e598129ad07e6ac75b43306c3cc157f3031ecc01a32266948a1a722c6a48c9af23e6c5230002ee9f5bb4af0da4a0e5a7952a9dd4a275,
0x9e590030037912000c55be27a0d45dcba0071422744f82b98462e5e827644a798e840146915dfa51770938001ab84f492958a40065cc0200353a0154e00000d0680451e62e5c80493b17e4f54d9433145047713f1da51402f530180038f1094229192097117e4e804943312504f213f3104f4c394500bd4c06000e3c4252323f,
0x8234ee4c2c6834b3aa9d3daa64f2a953aaa44e6a8ec30f00de448bda560000f58b34b62ad81a83856f8de9c127d2600043682f0e2a8a430ef0de448003824ec1a8b99770021b5508715411f8c606f224001bd2740d45c4bb0010da194389e6900a7c37912000df13906a2de5d49a870239e1c7080007a9f4bc91c0021b432871,
0x92f89e79e5baab62e5ca950f2a4a10a8f9da00e00fa980ca689650981282c4820c09b836aaa0f0f184026a1318e0124d9591c876e935d7a49762929dc24e146915d9a4b001c78d59092860f50892f2f05e154800359d495827c2f049c38aa80009f0bc9780021b46087131b2242097401a5ccbb9712ec5bcba9792385dcba06b,
0xb5168c50cb9129218029080202166148489a20e4c90793441a5f9059938425f292aac21e00109812001c780431c00a4c0bc27d260e0c0a37b0aedf4142b11e8e1008dbf0496dc61db91137000989e00e2844fb5109ad84c94ba0872c8c8cb40cd15079c64320c686131231ec504f31c2f8cb04c80400800cb99ad270d289b8a5,
0x8be4164760f0f14260480071e63402001a102125f0049415664fc5093d1404ec4545256515426800288d45a714207a5e45f1080148301010d3d842cca9073d6844eda0f56282d5841655f469570020080149831255ac7479c4a3291542680926c0f0f524602c914f4a433d0904c523f3129240780700643c00213024003a971e,
0x80a20e4cc8591e21e0000071e0104308420b23c094d48c434e258d28873461d85200713e72cd8a46146914001ae558a99542aa1406a8d61cd04a68cf89a73e0694f79a93dd328114c006f2f0159b148cf192abbc4a0ee12700035c6a8d609f3960dc4f00798219c5293977894051a45000281902ae356728f6a0e04148d5a20d,
0x9cd14801cd59ca13e04157ab8b9e7d6e5ab76be13dadab66a665a3184e8bead62b9f435e469dda4f146915e3255f7690c0032064e28158aac554aa15303727674c049433e65049d93f2744f47b13b1ea000a230e88e7440510b30a41c9900021c4208642030a0288489a21a7b08599520e7ae1089c82c7c80010e63ac48049ce,
0x80021d04c951d3642b11932c354eb08d502535a0fcd1913352310d389634a21e632c19823a25702614801c4f81055a461559155522e2e79f5b86b02ddabfb6eaf8d791a6863de238f568eaf625abc696aee27aba6a665a2b9f46be13e3184ef7690cd8a4678694dde25075671851a4578c95400037276281589d35732f85e1ac,
0xab018b2f425bb849c002e09ad14a7500086d0b01ac1848a1192242086f224001c2b860e05d4b700a20e1e0868e585c22e101972165fc848ea6542898e0278484f2650229780ad901ca13c01d578f814a09a578eb61e0ea0992a21e0038f81d78c955dc24e146917dda43756718000031406ac9580a21ab148596e2124ac8392a,
0xa56001704bc07117802886ac62165ee188e92127608396765a5aa4c9fc7287eee81fa13c01c529d4358734d592b1420ed559f95527e1539f735e1ded90296ec1e63d89861e0e801004a689660992a00a4c10981221e0000380363a2f4049f6e3e46d56917912661c2011564721e4244146915d59c6001704389772d43d1a88f9,
0x812001c780131e644c980416a594c74ff2ae2732f425bb849c002e09ab14a39164aae272c79641aa39a6b4ea1af1c92f85e0a400e27c0f0a1076aacfcaa93f0a9cfbdc502b70cccdb2052e24feb8758edd83cc8c2df2284647b1765d0069772d45cc9717125a5bc96489330ab48bb84022eed278a348aef1283ab38cac8e417b,
0x9ff91a0f3c38e1000e25bd0702e27582c86a2ea9cc634970d5e1c70800726df03816f3aa1ea470a30d8004ba00d0d60c0b992e2e24b4b792c2f249c379122f6958003857141c0bb4882d04c8831688422700010e642c740493204082c8f10931c83d67a0d59c8443490d59b09d6652f27d4ac9ed270d10ad6580400801c01a13,
0x800e3c0208692901442d6890931d0ad684272e74b89fd2a1e48401020f268834bf5253a44347280700643c00213025c7c0e800356291930080064190531c8424d0051092f842ceca1108443472d24081080cb80901704c9510f0000038f30e63400c8331d3b40b0351774ee80246838f0e384003897041c0b99d70581a8bb275,
0x800b82dd9a10712e66148489a000438864201344a48618521226a1093463a7690599b20e1e29919a85c22c0116a01202d950a264e1459198b63e3b18d84361e2926505a98e31e6189d97e1b25d86b95e1420992a14001c8780014a3938f81d13e041e325578694ddfa5177693ddba4d75671851a4500173ae09ab1c874108929,
0xa4514e91c53558089598650360100e4ce24319890476a3f311138a083b00c92407800ea4ca9a503c6bed449f98502c90c7d24514e91c53557197560225661940d8040391929046423f30f1481ec4a14a0ec0324901e003a932a68cd381e35f6a24f4bf00d2ee260b99262e2494bda56000c38bc1742dd1ec4c1408f41e4bc0bc,
0xb8a0d45b8b8172e3cc518c31d006394069751185dc66c8b0b121c1786c0025e49397b4ac1bc89000704e183516e2e05c98d8703a408107ad641ab5690ad4a3ab4e0e2d28302a08300a4164790981201202c859d961e0ea0992a21e0000071e628c600190c420420e80080726741b8fb8ac50a2a88d0000e9a903c6a2504c7016,
0x80a416478858cf2125c09d00947c0589ea0421e0010981221a4a4a280549203fa980c286510a0a0327e8080071e0100f523244484900b801648e805228ce4863f12094347eb640024861d52ccb8982f2b60ba98d8f41e6472d70e07498d17c2107410884221a3940480ba481021019761e0ea0992a21e000002786acdd9c1386,
0x83d0da9f4029ab13e9189e93904a6b4a29ab27268c3b1a918869c4b1a510e290038a1076ab5701af0ef6c814b760f31ec4c1750832216faaf5bce146809f026aad032a940aa9d6edc11785e49af1f03401c0d9b148c28d22bab38cac8e43b849c0018731d07a1c43b8982de4900030e2f05d23d8980408356e20f5b68456d106,
0x9093a42f9060202100290886941e5b10596d20e22293868a3e8268ca0882a3498f8ec62e1498894897e0ce5b947962242e1017b7451ada04570c345bf1a06f01eec708fb0c3c2c008e6a481da513768867c85ae38ae67a27ae2892b850981221a4a40480b8264a887800e3e0680381b286511dda4f76692dd6a485647200030e,
0xcb11217080bdb408ae1868b780f763847d8011cd4903b4433f15d734495ca4349480901704c9510f001c7c0d007036eed27bad490ac8e400061c0f436a7d00a6ac4f90827e764d0d821a6dec2bb463296dc61c4b5c92c8c893e012c48c793b17f0589014500bd4c06143288ac8e43af4920038f03d0da9f4029ab13e9189e140,
0x90d25202405c1325443c0071f03401c0dbb3496ebd24bad490ac8e400061c0f436a7d00a6ac4f9412405c121aea482ba6a62e847cb9c9d00927e764849d228280ca2805ea60300480b8264a887800e3e0680381b2865109e939000c381e86d4fa014d589f48c9109c9d92140290886920e2229386882a3498f8ec6225225f833,
0x89e00e29473ccc414cb04cd344b284c0971f03401c0d86f224ac8e43b849cf21220a348beed2180061c0f4380053586ac5013d28802885897212480838888363520b98f82a3498b8526266458894896e51e598c3962242dd146b6c15eda0456fc681bd1a16f01eec30f0b0434ec008e6944dda319468867e27aed896bb224aeb,
0xd5d41954978b5109a90901454143d4c06320394abc7c3840237000989e00e29473ccc414cb04cd344b284c0971f03401c0d86f224ac8e43b849cf21220a348beed2180061c0f4380053586ac5013f1ce08c35001b1a0d0369394f85e123a0b48abc1588f4ababbea72ee6a2135202048a8283a980c640729578f8708046e0013,
0x86f224ac8e43ad490f192abc44a8f01293bc4a0ee1270a348beed21bab38c0018703d35650d8893941c1a800d9534c1b49027c2f0ac506b5934ad54d245c5e7160d1f53019c7c0d0070377100f38c293720d106f224ac8e43c04a4ef12800061c0f4380053586ac4f94124008c35001b1a0d0369394f85e123a0b48abc9588f4,
0x9788c4856302148b884e2a0f30e21dd58a0d6f2115c900e654289c8212650845c6149648841c20116384c1aa9a4b6a242e701099408ae620f9906a2e41a298869ee201eb8004c020048b0bd04f0070064ad901ca1422a65814801202e0992a21e000d6846684086239d128a017a980ce3e0680381b55e3e05282695e3acbda56,
0x89f1e80810892f41a2f88400a41e5b085897a3e8260d8d44260488692901202e0992a21e0038f81a00e06c8388882a3490596da3282188939000c381e9ab2860158b12f01a5dca51714345bc351734325d420c7d3592510c4963572410bc881821b00086b047664d559b0db654d358d068d7cd4b5d42cd64d2b5109a5e493a7c,
0xa1a2de1a8b9a192ea1064a21892c6ae4821791030436001b326aaca9a60d608daea166b2696cd86db1a0d2302148b884d3e178724039c8212650845c6149648841588f4708046e7010b9883e641a8b9068a621a7b8004cbc92796c149591c876692cbda560de449e3255788951e02527709380075207a6acd61436bc1c1a8317,
0x89a21a4a40480b8264a887800e3e0680381b14a09a578eb78694ddba4d7567180030e356cac018eb00e2845509f1e92d82931625ed4426c541e6c709800901704c9510f000294131ad08d2bc75b4204311ce894500bd4c0671f03401c0d8a348aecd25bab38c0018703d35650daf07000a3d0a337e1fd6eca3c821fa5d806971,
0x86f224ac8e400061d2bad937a6f8c59bf386726c72e083d2385f0841d021a4a40480b8264a887800e3e0680381b000c3801b14630c69080f40ee1c07a31c260010020031d6d7cd4c6242a02405c1325443c0071f03401c0d80061c0f4d59436561dced31c268c9c28b1b08682ccd9070f131c63cbb0d74c8cd42e11628095c20,
0x98a47e6252480f001d481e14325e034b9af92e263241af88fe6b6c30f0b0434da513768c5ca279e72840249d88a282bdc9faf627abd62a84d8c66a5a80346bc1b4bb853b1808ecd0319100c0ba96e0d4004b79d50e22f0369812f2472bf1834f85e158a1b35a119a102188e744a2805ea60338f81a00e06dbb829708044bda56,
0x80a21633c83afc2122fc8692901202e0992a21e0038f81a00e06c0030e422509232432765200510b19e41d7d93a012424b893d1905047713f1da5140290d25202405c1325443c0014325fd4c0671f03401c0d80061c8441e2464824e40493b5f4504f213f3104f4c394500a50c97800ea40f11f93702c91cf52453d290cf4241,
0x844acc3280024847c901afb516549081b97102c90d0f24514e91c5354e43b560225661940d8043462fc0e41c83b00c92407a3f26f1481ea41190003a903c27ad7da8b2a69c5c0bf34f438d1d7e800ea40f2db13d6556f9afb515625b4bf34f06ad1c69d8b08f60cd6c862971f8c6000ea40f1bd13d654e09afb510d69f4b896c,
0x86e6ee0a452826b8612a5f86c9723fe5b8aab721565a89f966356588a9b660ee5785021a4a40480b61e0ea0992a21e00036854b140d5a7170ea6030bda560de449591c8770939e325536291bdda43756719dda4f76a931d9a4b762929d7a4975a9200071e0784f5bd0036bed453eb2a210e09a3b421425c80b24514e91c53558,
0x91f34644cd48c434e258d288795c0985200713e04156afe362919d59c6146915e3255000aa1550a03546b2e71131de5c8069770a721c239712d92201806a0025d4b716f3aa5e4938712e6e1008dc00e52f413b1d0814942139201c840e85ce0b4c643e3150cd32c511aa04a6bc31b8702e6a4389a70e0df4141ad156694379a3,
0x9771585bc351731de5e57fc8f1ad2582cc8708f1fcd69712d96281ab4e2e16086997b4ac003a903c27ade9afb514faca9c1347b26e29c986b2f872c4f00735e18c5297c54e2dee7113564723dda43146914002aa140aa0d51ac226094d791f352464d187634e258d288795c098d8a46756718002a85546a8d62a614a5f0129af,
0x8010d65f1c900e7160cae7010b8004ee387d13c01e6104814a314d61133564aec91ae1425c9ab0d86862b6238f68b435d548b8a9665d8783a8264a88780049203d55a1f5625b6db94c0da152c503569c5c3a980c70605037912564721e3255770939dfa511469140071e0784f5bd0036bed453eb2a2116f9a38392e4034ba8a3,
0xa4a564720bda56001c78a10036549e8842460d65c1c31722f01c2e798701a5e5809773ca5d4c696f3cd1f9801732ee5c4bb0700025ed2b06f224001bd2724f09e9c106c68c9d13b06a2f887921171a9c8741b0080725c81d80649203d1f937482323a980c001c781e13d6f400dafb514faca8845be68e5c91049729a5e05e070,
0xcca0b53002dcbf0d92ec35cb71552cc6acb11537140a9b148cf192abbc4a0eed27bb749aecd25baf492eb5242b23900019534f71173850988085490202103a0c7013b190f8c54334bc0e52e47fcb513f704088a0256e14b71aa6065d0069771585bc354960b2abd8139201c43494809016c3c1d41325443c003b849ced5263b1,
0x8a66a6659aeb086aa172b30ca4eac1c1b008b06c181c8c968e5c8368545625b5c181455687c1d8062864be250a58ae67a2c87e8c2885548b8b6e5313983e4f22bac61b04f66becd305b140d5a7170ea603051a45778941591c8001c781e13d6f400dafb514faca8845be2d8094d58a235ec10d487135a060d387034a1bcd186e,
0x8a91405b558b11726c404f810556c3d54b0e362919e325577693ddba4d76692dd7a4975a921591c8000d7d9534f007738b90c535844c520073564ac51a4500000d542aa13cac05016d18a6b0898a400e6ac958a131173cc389f03d7140a87161a5e5861731dee1d85b8906d21c239712d81a8be27761563d84d993556443fa47,
0x9781405b5dba4d001d49a78035542795427c5605e01727d2d96fd8ab83628dec912791b29dcd927536321d1147f6269cc1f27b35f66818b9201d738b934e2e1d4c0627f4aeac8e47871c20038f03c27ad7da8b2a006420358702ea5f0129af6246ac511a90e26b40c1a70e0694379a30dd3282d4bf0d92ec35cb71552cc6acb1,
0xbaf492ac8e43bc4a00038f03c27ad7da8b2a0064203597112c5b2df8494f85e05016d562469548b8b6e531538b7b9c5c9a7170ea6031dba4d5647200071e0784f5afb5165400c842aa558279bd11a3a86b0e68a400e6ac958a109370111dbe4386bc8d0a348aedd26fbb486001a8b4f006a99552ac13caa15891a0312ec359ac,
0x9b148ceace30a348aecd25fbb486ef1282b23900038f03c27ad7da8b2a0064203597310e094d68f935e47cd2914352310d187634e25a5e84b95c098520073564ac508b9b6c15dbd11a13e07956918556456e2815b86666ddb187120b1c38e36fe48e4683c916c5e41b1654e2dee717269c5c3a980c362919dc24e75671851a45,
0x97c0e2534b98872e2258bb8ac2de1aa4b05972403ae717269c5c3a980c2f6959591c8001c781e13d6bed45950032101ac4382534e458d28873461da5702614801c5096335e724d6b1c356c6cd49c7b744555511a13e079569185522e2e2815b86666db94c7120b1c38e36f648a46838916c6a3fb1954e2dee717269c5c3a980c,
0x82435872c4f00735e18c528763564ac50849b7c052e00d0704151c231db140d6c61b04f80b93d9000d80053985f4ea1793b85d4f2539dba4d146917dda435647213fa57f0e38437912000d45a780354c1a8bb87012c094d791f34e458d291435a750d48c43461da5702655a45cd8a46756718002a6b826a85287601a5e493975,
0xb1fb80342da045b140d6dc028708191bc1ac4f86cdbe1754e631a4412c8f8c78b700d2ee258360010e22e23d89876e93451a45564721d8a4af0e384bda560de4480075227ad45a780361ca98351782e45c0ba0c42da2841dab144627c09aab40caa502db20537045e3760f2eace33b849cac8e40006a200cbc47a0e22e00c4bb,
0x8370b8d5c2435403f30c3ecc006e278038a53c5329919ac2266ac958a1094aad912a9643718195c202ee283d3860b01b00087117123851c8a1191ec5dc590fd1686bbbf4a2ef1280a348af192abbb49eac8e406f2240001d03c27ad7da88030d45e0ba8e30492e80c09e00e6b0898a50ed6f80a1ab256aa5903820a82842aaab,
0x8711711ec4c1751c60ec033b749a28d22fbb486ac8e47871c21bc89000ea40f09eb5f6a2d3c01b0e54c1a8bc0640312ec121ac396278039af0c62943b1ab2562845cdc01a16f80a5b60aee103238205ede8bb2753ff22096c862961b000bb749a28d22fbb486ac8e43af493e1c7086f224001a780354c1a8381712280201c8d8,
0x82042289507a24a66c91068be4164761714f21021c350642f21d9c900e54e2dee717201202d8783a42604a0992a21e001a7170ea6031591c8001c781e13d6bed459500310e5364b2200e049c0035f7265e43b018976090d61cb13c01cd786314a1d8d592b142126e00d0b7c051c20647045dd3ba009104b8b90c42e245036001,
0x9002ec034b98382e20f13b8814ea2013c8ae2ea1064602cb200dac60239100c1c401555658954961708046e201eb8004cb786a0e25364b0594e60facd03176e935591c84fe95fc38e12f6959de2507709380006b2f0d3dc9b1b14027c5c02041647908a2541e89106b2721253e99b2685ec950981221a4a40071e010015950b7,
0x807346cacd2b2a34eca44f82b362919d59c6146915dc24e0006b25e0a017c0b93d9004f25393fa57f0e384000704e49d13b27c2ee38c069731de5c4a597b4ac000bc1762dc5d2430c4008014980070060259431d3fc00c95f1f03b2f425bb849c000500a53562f8899ab0866b40c4bb0496f80a38208f6281aa7c05d21866a7b,
0xcb11522800389f1de0f426c6309d1504544c1071204883b00dd4c010a50972f07cbc64aaac8e43b1494eb5240a348aee12700035a1c0b7b51276450414b5112d2039db80500e00437c3aa0dc27b9201cd780e5ce0213281103b00dd4c013b1494ac8e43c64aa000d68702df1363103c13e3bc129af23e6a48c9ab17d2b8130a4,
0x94325fd4c013b1494ac8e43c64aaef1280a348aee1277871c2000d68702ded441e14089a4540ab8906d7102dd910ff3040fb550b80d80406a2ea0e464b7d050d1c55db90ab2cc6a83b00dd4c012b2390ef1283b1494ebd2480035a5bd3903c8971613e8a122a0726505a6be13ee780e06c021c99d50722c1be82868a2bedc855,
0x93b228e4807350033738084bc0560ec0314500b211134970d450c97f53004ac8e43bb49eed52606f224f192abb849c000d68702de0f01c93c4fa27c8b08296a225a4073b700a01c0086f87541b85c724039aa01fb9c0426003713c01c509154f86ce2c87e8942949e00927ecb01d80628a014bc9274e63185284b9783e49d914,
0xc970d42946806f224ac8e43ab38cf192abb849c28d2280035a1c0b7b43230024a0b3027ecbc9e9b328a014007522f05bca113a4f845d973773996c90db851a0d081fab018b704ea4ae04cac8e43ab38c000d68702de2946801770c346e1833b1c23e5f02d6a4638a000927ecb62890269a36a5c901b78211c00b10d800435859,
0x93a4f8450075ce0b4e4ceaccb038df41435f09f6e42a836010280038392a227c7783d042d448a46309d1504544c10711c7a83b00dd4c010a51a0d0c8c2b2390f192abb149428d2280035a1c0b793b1de45ca1a274fa60ebf9810d800435859276451bb829724039a8019b66542e70109780ac4f00714214257046ea6008bc927,
0xb4b270df4144bf0d92ec35cb71556e42a83b00c51402b5022e9f08a13b1de5e493f530042946827318cac8e43bc4a0eed27bb749aecd25bb1495e1c7080035a1c0b79421424541186a2eae1008b7d051700395b90aa2800389f0576341a4bd032ac8e43b849cec5250a348a000d696f4e42913eb5022e45ca1a27001d48bc16f,
0x89e00e2848ab5022e9f08a17924e2946827318c4ec7794500bd4c017871c2ef1280a348aec5252b2390f192a80035a1c0b79420784540494111a4fc6d93d0fd1507dc580b8000a213a6a2509aa837232055c4836b8816ec887f98207daa85c06c0201c99c8b236e2714127c0249e90389a454a098e07a5e4351756a60b5a7818,
0xc1325515426c460420249b10f00001c0183c25fc7cda14222ad408ba7c2284ec77b432302946827318dd4c0117924fe1c7080035a1c0b78c60125049d93f2744f47b4460420f08a94500bd4c013432304ec7780035a1c0b794222a40c9e11689a1cc1c008076019a488296a226dc0286f8755c900eb9c0401b9196a807e60037,
0x8e34ee1753a85e4e617c37912f0e3840007095ee4dbb32a2ee3bc038a10a027cdacae08d33514342042d84c94473a3190c830f098cb04c94500a294a283c25fd4c0141325443c005344b345c68213025c7cda0a348aeace33c8488000d694300a264102112d683c90a0d2ca82ce780042545c6800400a4c00183a63a3cd871f3,
0x94528a017a9802286265de25077093851a450006b45003d1d25ec8500a8623a4849d820e59d969908ca649b02289986d44f00714214257046684086239d161e0e80100400a26486929a689660992a14a514049364260488780000e00c1e12fe3e6d0a2805ea6009e4244146915d59c60006b4a18990b325c5606a0021b49427c,
0x97924e5bc6323f26ee1008dc0026e48075ce020ddc14db32a00e00403723250c4cb500332f015b5403f3001b94500a0ec037530040f4748a10a12b8232b23901bc893b749aeed27bab38cef1283b849cf192a80035a1c1a180413e4ea2a0f3012504d193f1424f45013b115164d245509ad500fb500333001bcbc056278038a5,
0xa52778941dc24e0006b43834300827c1c93f2280bdc18140d8006df8240d62e25d01890c311a70742ee3beab05665654d8d1b785c8aa0fa2921826a1089c0100100183a2ea5ba0992a70e05c8780000e00ee183361c8058e060e3e0aa5f02da942b5230166a4639219524823ba2393b48a29ca0009ab06d89f8a127a2812480f,
0xb83028c9199320165c7c155bf0489180b4ba030c38cba4519d58198d5c2a8d381cd4a15a90c662411db175164591b714830c472749240797924e5bc6323f26e0f4748a10a1d4c0138402370009b5403f3001bb8802b7100f358457310d3b9201d738083770536cca84ae08c5ed2b2b2390eed27baf492edd26bab38cf192abc0,
0xcae08c5ed2b2b2390efd28bb749aebd24bab38cf192abc44a8ef1283b849c000d68706860104f93a1de034ba96e2e2759c38176f615ee1833b6e30e5f02d9642ada907568ccd8bb8efab424aa722f65654d8f22e6247ca1722d846cd60b99521402884b3421a61883955852cce129840100100183a8264a8b99d721e00003803,
0x8ab61c65d228ce4863f2b23386ac362ae15469c0e5a30c9a942b5208c88c28862d0d78b21fa2903d894296238f62780249f9142822362a0f30700201b919076018a280549203ca18992f249cb78c647e4dc1e8e9142143a98026a00665e02b708046e00136a807e60037710056e201e6b8cde641a872403ae70106ee0a6d9950,
0xa3f26e0f4748a10a12b823753004ac8e43bb49e1bc893b749af192abb849ceace300035a1c1a180413e0e82097401b220b41771decaca9c2e29e4200510b676434c31072ab0b59d4253080200200307504c951733ae5c4eb10f00001c01b8b064e0c0a37b0aeca19cb20165c7c155c70fb6fc125b71869180b4c20912e80c4b2,
0x801b7e0925f02d0d62e25d0186a41d5a7074ab424aab05663c8b98d1b7846cfa0fb3d20c02886a2a2168b48494f85e54c040040060ea0992a21e0000380365429b8f82a48c0598719748a339218fc48250eb333ca942b41c00806e3de3184e88e3d49d0ef724039af01c708046e701099408ae00130760192480f2f249cb78c6,
0xb408aa5441c00806e3de238f32763bdaab3f6a23e5580c59823a25e84b076018a2805ea6008a189907a3a45085095c119de250770939d59c60006b5a18a518a024a093b27e4e89e8f628a017a9802286264001ad27511c798080725441b9d38a82280003a1400f158b502763bcb71741885dc66b8702f21c17b8302970c1986c,
0x8f525443da10008263cc682136820028b8d015b52c740380108fc9b8040740f47489e00e284280371ee29462cae08c0ec0324901fd4c014471de28d22bab38c000d68706860e87993b1ea000d6c471de1328b8d08264a90981221e0038f82a48c0598719748a339218fc48250c0024847c016a58e8012504d193f1424f450459,
0x9ad13e014503536aed6da78b70021ac1606d05f2341e4861885c0069733ae1bc8917b4ac001c49780e05b8ba3822ec3d8b5327208c8cab31f12724c6e48f1ad22c5986a0021b42a596461648d758e11f6281aa7c1c69dc2ea750bc9cc2f809017c7c0d0070361bc897871c304c798000e0c39a9b576b6e19c538e69ee0801177,
0x8021ea5d87b3830296fc124ba030a9cdc3500332f015b8802b7100f16f18cc709832a16e02405f1f03401c0db0f098e2c195c70fb3082438f0c572c6ecc61285d4b738702f70c19cbe05ae10088711785e43b39201d7380835e039328115c0026ac8e43b749aee1273c64aaeed27bc34a6efd28c131e745c683bc4a1eed21800,
0x8f90fc4f004c582a84fc661412a55750614500bd4c01143132000d683c072d549d2431da0249e8c82823b89f8ed28a017a9802286264001ad0784e9208c80124fc3093d07b14c1cb4f16ed68acb562b0d483a94120b5891955e463568ab94500bd4c01143132000d683c07227c028a02749147a9da6362e0838780d425a1708b,
0x80000a8418d1140021ac5986d0b163847c8a1269f071a770ba9d42f2730be5d87b1752dce1c0bb1e68970c19d5a6872f816b84022e200adc403c5bc630711785e43b39201d7380835e039328115c002715ccf3830296fc124ba030d381cc5207a1bc897871c2ac8e43bb49eedd26bb849cf192abbc4a0000d683913e91c9eb53,
0x848974062590ab6ac361a703968c3262d0d78a40f6250a5710056e201e2de318388bc2f21d9c900eb9c041af01c99408ae00132f695837912564721dfa5176e935d7a49770939e3255778940001ad07227c028a048e4f461820416479079ed41ad18848f1a46d160f8c221a4a40480b42604b8f81a00e06d8784c8263ce8b8d0,
0xbb749aee1273c64aaef12800035a0e44f80514091c36b4f22a0b93c8d94e6568ba00d4f66e4bb8cd2e252d3a8b54ee2d13fa57f0e384bda560005e03816e2e521ac527c6363e4069751465dc66c8f0f521c1786c0021ac5c31a22884434d270d0c7c4955b0ead4c7c9733ae5c4eb38b064e0c0a37b0af71c3edbf0496dc61cc2,
0xf530045ed2b2b2390f0d29bbf4a2eed27bbc4a0ee1273c64aa000d683c07227c028a02741b48a8b76b4565ab1586a41d6b1107abc41aad09264c4f99113d63c1a29713fa543ca930694204518d8f94fa0d6c585490e0bcb99d7706052df824974061c4015b88078b78c60e22f0bc87672403ae70106bc07265022b8004d591c8,
0x96e71e189c583270e05ee58ddb8e1f6e183398c2526104897c0b5ad15b6ac3618f0686a463a2f1bb8b46ea930692800250811427e1858d8568a60e6ab87469e4541d80628a014a18996a00665e02b708044b78c60e22f0bc87672403ae70106bc07265022b8004c9e8c348c059218ed6a807e6003748a3d5208c847e4dd2480f,
0x805ea6008a18996a00665e02b4f838cbb00d2e20f0b98389180b0ba8419100c1c20112de3193b8814ea202c8036710056e201e4e60facd0310e22f0bc87672403ae70106bc07265022b8004d591c877693ddc24e78c955de2502f6958001ad0780e44f80527491c9e06b69c458069732105c4ae17712724c42c8f0f522c2c175,
0xb1b170d388b06a0021b48a93d1869180b2431da904642451ea92407a3f26fd4c0135403f3001b8711785e43b39201d7380835e039328115c00261bc893b849cf192aab2390ef12800035a0f01c89f00a2809d0b702ee1859dc306722849d8e11f2f816b1e0d0d48c75260d250004a102284fc30b1b0ad14c1cd570e80ec03145,
0xdb51212c057b441611204893a16e1bc892b2390edd26bad490ee1273c64aaef12800035a0f01c89f00a281a78c302c90ca42412728408a247690924079431328fc9bf53004c3c2624568f04c79d171a0000d683c00a4eeabb1a1862ddad1596ac561a9075ac441eaf106ab42499313e6444f58f068a5c4fe950f2a4c1a508114,
0xd171a0ee1273c64aaef12800035a8f81c89f00a4ed2024248c454069732125c44a97729521458c810cb1f4d617b4ac000bc16e6f0df1c03112e81b47a8f94fa23ac585490e0bec087b0d8004358b863430cb99d7706052df824aacd265d018710056e201e2de318388bc2f21d9c900eb9c041af01c99408ae00138a68cdbc845,
0x80a488058858cf2122fd2480fea6008a1899708045c4015b88078b78c60e22f0bc87672403ae70106bc07265022b8004c8692901202c87800e3e0680381b61e131bc845b6a242580af6882c2240916fa0a2dc889968209a407389820dc0884b7a4065c0da69840a280de2f695837912564721dda4f76a931d8a4a75a922098f3,
0x822b8004c8692901202c87800e3e0680381b61e130bda560de449591c877693ddaa4c762929d6a488263ce8b8d0770939e3255778940001ad0780e44f8051402211a58011d1f0a527c1c65d806a771029d4401730705c41e27307d6401b48c0596681886a0021b47a9752dce1c0bdc30672f816b101a4d483ac14111568ab906,
0xdc30672f816b520eac406955a1250504431e0d0418055260d242cae9091e28408a41f184c6c2b24622a90c7d24146b55c3a34f186e044237d050de422dbd2036e444db51212e06d4b41052c057b4c204d2039b441611406f44c1071204893a16e8fc9bf53004e1008b8802b7100f16f18c1c45e1790ece48075ce020d780e4ca,
0x9782dc5c99506b1860249f94127a2949d89128263a2799c896326248b06a60b5a593868e2ada28af97e1b25b8aa966356588a9076018a2805ea6008a189977693dd9a4b75e925d6a480006b41e0396a22845ba34b0023a3e14a4f838cbb00d4ee2053a8802e60e0b883c4e60fac80369180b2cd0310d4004368f52ea5b9c3817,
0x8186b456eae15469c0e62f15e8b236e2906154e6e1a80199780adc20116a807e60037710056e201e2de318388bc2f21d9c900eb9c041af01c99408ae001321e0038f82a0de449591c878694ddba4d770939e3255778943dda430006b41c89f48e4300193f12c034b883c2ea104bb8ac9180b24403092c164bda56000e15c4b93,
0x96f18c1c45e1790ece48075ce020d780e4ca045700098051102845bb500332f015a4119090c76b5403f3001bab2390edd26c131e6ef1283b849cf192afbb486000d683c0735284f93a6a4190851741ed24c4297712c1b00086b186cac45c2f0f0418051733aee3c3110b2fe4247538302972c6ec242796fc124c6128c80594ba,
0xa750bc9cc2ff1f2361bc897871c2001c2b897261c00235370c5dc438532ec3d98e9da2ea105c18146362e244030b7e090838780d41925d01885c22da703965421e2903d2780249f8960040108692901202c0380361e2db8f82a48c05922957ab61d4a098e54e6e01d80628a0152480f2862651f937ea6009c2011710056e201e,
0xcbc0565ed2b06f224ac8e44131e6f0d29bbf4a2edd26bbb49eee1273c64aaef12800035a0f01cd4a13e4e8320382e430e4602c000e15c4b932f05b99506b12c08107a3741a6f50884241666e941bca481029919a004010049326408d98e0536542b24602c9100c24b0590d4004368d1b1c23d0981221e000038034f838d3b85d,
0x86048c059ad15b6ac362ac1b648a4162f1bb8b46ea2a88d2800249f86127a0f629839aae1d1a7818976092df0147043d8bb8872ea5b9c3817b860ce5f02d6a4191218ed482320a280549203ca189947e4dfa9802708045aa01f9800ddc4015b88078b78c60e22f0bc87672403ae70106bc07265022b8004c028881422dda8019,
0xdce020d780e4ca04570009b7908b6d4484b015eedd26ab239104c79bc34a6efd28bbb49e9fd2bf871c25ed2b3ad490ee1273c64aa000d6a3e0735284fb456f8e003687501a5c4ae17321123c3d49310a1b00086b12ccac45c2f0f0418ed002008e3c3138b0640240580700772c6edc70fac6c2b30f16dc7c154c61293082431c,
0xb4c48a55eb1959abe562ad8756b6251ab8486a60b6638dd9861f65f833632d2d8ab4a6383838f964b9418ae3032b8405d3d02e71c216c60c17145a1c316e4f23664910a91210643a222e8034bb8e34ee438b99094ea434b88954fa2393990cb1242e428b1b0a37e40865b021ed2480fea6009c20112de318388bc2f21d9c900e,
0x8051102845b96f18c1c45e1790ece480735e038e200ab84022d400cdce021328115c403d70009cbc0568fc9bf530045ed2b06f224ac8e43b5498ec5253c64aaef1283b849c000d683c0735284f8640496f80a4ba030e082a34e0e96287cd560acc687a211085490200022d402405b2720ec8c8331f124c3c5b24602c90da6a41,
0x8ea42210a1213ca481018c9be62a3000100421a4a642a3990257c04932b108e2c210f6408d98e0534f838c8780000e00cbb00de3e91d3b8814ea200b98382e20f0ba8414e60f93c8aeb200da4602c9100c2cd031b1808c350010da1d5c08846fa0a2de901b722265c0da968209a61026901cda20b08a037a260838902449d064,
0x84a2f249cb78c60e25cee007297a065bb829b660ec37912f0e385591c8778941d59c6770939dda4f78694ddba4d0006b5a10a1480d409f875012504a113f1424f45013b11515ccec552a2d4c16b5116f2fc360a000e27c3254b69c51402f5300450c4c83d04311c778a504d2bc1fbbb49e28d22bab38c000d6b42072190e8109,
0x8006ecde1be380704e19ab38a6a0e143816ee3c00c350760021b46086b0616341a4890a69f071a770ba9d42f2730be5d87b31d476e200aa4602d7102da454653040fd6337ed542e55947490c6645e2bd1646dc5414292407a3f26e0d8040390c80ec037530040f410c471dee0c0a5bf092d6c4a4c718e5d4b7384022e1c0bdc3,
0xa432a5178ddc5a375158a124901e8fc9b9752dc5e493f871c25ed2b4131e6003a903c06edd9bc37c700e09a93866ace29ad54a480d41c28702dc504440539103058e8e5b1a0d18c9be62a3013e0e34f28f0bb0c44ee438b99094ea434b88954e6432c78d190e0bec490b90a2c6c28df902196c087b0d8004ba96e2f249c37912,
0xb5709130c4eb8b06571c4335b12931c63a411900f410c471df04c79ab2390ef1283b849cf0d29bbf4a2eed27bb749aed5263b1494eb5243ab38c000d6b421435289d3500ea38d3b85d4ea1793985f2ec034b9b512e2d413e834b1808c350760045a80480b64e41d878b6e3e0a99190663e24923016ac66feaf9c0ab6d3d22905,
0x816b8816d22a3198207d218faabe701aa85cab28eaab8cb8b435e2c87e8a82822903d278024a088827e1d4b78c62f249cba96e0e25cdc2011b801ca5e81928a0152480f2862651f93706c0201c86407601ba98026ee0a6d983b6f2116da8e26fa0a2dc855702212de91069e0625d86b706052df8496a60b65f86c70e05ee184a,
0xa7c1c69e4a72770ba9d42f2730be5cceb86f225e1c708006ece01c13866ace29c7354713c798e8080e05b8b83146445dc4803d278026298cb27e332ab0fa28a014a189906c0201c86407601ba980207a086238ef0006b5a134e274501218880ec1ac1800200922429805260024058070065d87b31d476c3c5b71f054e200aa46,
0x8584f23653b9b24ea6c53995a92442a4508c2e83d8bb8906464198d85662a8f6af9c0aae32ea89c18b435e2903d89840d09812e3e0a80480b2f249d3fa570de44bc38e18263cc000376ecd21c034e704e19ab38a71cd51c4a4761cc743816e2e04f44916a0063959390463e24d8c9be9262164585890a2c4360010d60dac887f,
0x9c54f40bac98d6b1e2cd3c8d94e656a470a3914231c3817b86129c5832b8e2190981201202d3a8804ee2053fa57f0e386098f3564721dfa5177693c000a1e3cc398e870634c9835d91b2a9f0ba81204083d1ba0d37a82c99a110854a0de1063b5490200022d4c9ce231f386c80e127a05c9f43fd971b963c59d9006c1a80086d,
0xbbb49eedd26bb5498ec5253af492eace300035a0dc5093a280d5123b0e63a1c0090e34e617cbb0f62ea0493e87f4ee2053a880b2883ac8036706052df8492f249fc38e1564721dba4d000285aa389e3cc398e8702dcc699338d0d60481020d37a82c99a1108483daa528378418ed5240814b1a98022d4c91a931f386c80e1323,
0x95e8ba8b22906127c0249e8922e2758b78c62f249ca2805ea6008a18996ee0a6d983b6f615edb8b969220a5a89f6fa0a2dc855702212de91069e0625d86b706052df84970e05ee184a6ae1226189d7160cae38866b6252638c771e18ae5911710056e205b98207f8f82a01202c37912564721e02528263cdde25078694ddfa51,
0x94131d560223500ea9046414500a924079431328fc9b8360100e43203b00dd4c0103d04311c77b770536cc1db4f0312ec35b5305b2fc362b2390ef1283bb49eedd26bab38c000d6b421435289d012120c8cab3151805d87b17511923c3d48b0b12043286c0021ac0938c293721ab32720f31515b1b0ad58cdfb596ab55c65c5e,
0xc8f0f522c2c0031ca1b00086b06366c36a7c1c69e4a72770ba9d42f2730be5d87b1733ae5c4eb17924e1bc897871c2001bb37a704e19ab38a71cd79c9f1e628c60040702dc5d18eb890ea260bc9402ea2ec0034261d1ec100982f2500ba96f8f41e6469fd0e00498e06061e2d923016486221c4015b8816e6081f48a29daa919,
0xdc710ce3c315cb2225ed2b2b2390f0d29bbf4a2000509782dc5d0359764f2258212101e9490200020080144900901704c7980061cc518c00663ac998d09427e8408a52f27c0019331a00a24871a770ba9d42f7871c2000382724f85dc481312ec312468e690e0bc003822f05b8ba3886421b44416a64e4119195663e24e49885,
0xcc313ae2c195c710ce3c315cb222e48075ce0b532c0e007007c7c150090165e49396f18c5ed2b27f4ae1bc893bc4a0ac8e44131e6f192abc34a6efd28bbb49eedd26baf492eace300035a0dc50b5e48ec398a3180e05d18e8750848407a52408000187314630c758d003140034b99082e2572498dc91e35acb358b24d5dc5832,
0x80035a0dc50b5e48ec398a3180e05d03a8f2a564f508114008010018a0646716c98d691c570b800d2e6422498dcb2c711930946366e53d02e4f22593b8b44ea2d6c584790c310bb8904fa1b53983eb340c4350010da221900b2ab8581aa01f98016ee28157121d5bb829b660edbd857b6e2e5c1814b7e125c3817b86129ab848,
0x823b340c435076708046e007297a064010046a211002930ab21818e8756ee0a6d983b6f2116da8e26fa0a2dc855702212de910706052df84970e05ee184a6ae1226189d7160cae388672403ae705a99607003803e3e0a80480b2f249cb78c64fe95d591c877093a098f378c955dfa5177693ddba4d76a931d8a4a75a921d59c6,
0xb491052d44fd5547d1406f34d1b52e47fb9201d7382d4cb038d7c27c6309c4e8090360100e43203b00dd4c0103d04311c77bbc4a0ac8e427f4aeee12706f225e1c70c131e6f192abb5498ec5253c34a6efd28bbb49eeace300035ad0850d4a48e100172771689d45ad8b08f218621770a69ec7027915c9f436a7307d2201858c,
0x9d042210a920400045a9939c46467158f9c36381813d02eab01113e86d6a0066cb8dcb2635ac78b3b340c65e0720d4006e08110da161c296e4f23653b9b24ea6c53995a92442a470a3914230ba0750e21e63d82021a4a40480b632d658aa3d61e2db8f82a6ee0a6d983b70e05ee184a7160cae388671e18ae5911aa270626083,
0xb9370a1c0ba16e4f41ac3a80400a4500489c00622d8d9b9638381951afb1611ec6023b340c435001422d6e178780da0bc8300a84026a430c421633c848bf21ad688780000e00cbb900e3e590bc9270de44bc38e10005081bb82276e4d2324570a1c0ba16e4f61082ddc502b3040fb8906cd54b05913855745932127909475108,
0x89f6fa0a2dc85569a36a5c8ff702212de910706052df84970e05ee184a6ae1226189d7160cae388671e18ae59118263cc37912564721dc24e78c955e1a5377e945dda4f76e935daa4c762929d6a48756718001ad684286a501205c9dc5a27516b62c23c861885dc4827915c9f436a7307d63011d9a0625e493a7f4ae001c135e,
0xc7b30162485c851636146fc810cb6043d86c0021ac3aa7b0845bc6317924e5d4b70712e6e1008dc00e52f40cb5108956453a4402c91c2039201d7382d4cb03890daea416b8d7c27d5547d544e0c6309d1406f44c1064e80924901e50c4ca3f26e0d8040390c80ec037530040f410c471deddc14db3076de422db51c4d24414b5,
0xb830296fc2490f001c7c1517924e5bc6317b4ade1c70a7f4aeac8e43b849cef1283b749a000d683714291c04a7a0e05d035976084310bb98290e0be3d980000dd9c130f2f05b8ba06d0805a80187601202d87982e3e91d939046465593ca3c63e24cbb0c44ee438b99094ea434b88954e64324988591e1eac78d19161624382f,
0xa570009e13a27a4ec9c93e02e04a6c52300035c6a0d31a4358688d502501a5ed2b0002dc5e0bb1742e05c806807146914000a4140278038010de448000700d41b00080d2e6d7cb8b5e4e40b93e834b1808dc2011b801ca5e8196a2112ac86063a4c9900b2ab8581aa01f4ee2d13a8b598016ec5847b8a0553c89690c311c48f6,
0x80e56472000392b9e038312b2390002e538f0c40c9591c8001719c583202aac8e40007117140a817564720005c270e05c08ab2390001c25c1022051591c80016f9c1814108ac8e4000b78e042c146564720005ba6fe15c142b2390002dc37d05015d591c80016d9bd84808aac8e4000b68de422829564720005b26ee0a41727f,
0xbb149400050cb512c225d8a4a00027edccb51122e5d7a49000286db8901aaebd248001432cc460e275a920000a1b6a22c54bad49000050cb1108099d59c60012b852826076eace30001436cc1d850756718000a195e14005c131e600187009016132098f3a2e3400000561e1305d5171a0001878031047ed591c8000e52e8878,
0x8001432f2e0072026ee127000b8027c0982b770938004bc13e0ac24bb749a00050dbf0921addba4d0002865d86b048edd2680013f2eedf824220ed5260001436f4548ff76a930000a197229c80bb54980004fdbd972284b1bb349600050dbb1402a9d9a4b0002865b89f28eecd2580013f6ee5b89d0aaec5250001436e42a89f,
0x89f020089e32550013284f82218ef0d2980014331c5b0dd78694c0009fb9731c5508677e944000a1b8e2183ebbf4a20004fdc79861f42dbbc4a000050dc498016c0f3bc4a0002e209f03c0ddde2500013004f837094eed2780014370c2506c77693c000a197e1b019bbb49e0004fdc397e0cc25bb849c0025e8a50961c9dc24e,
0xa770ba9d42f2730be4f41e93f0c20003817435a1acbbb828a4e142d063564723dda43000290d78631f1eed218001486ad578bf201e1c708000e05dd3d8ba0bbe1c708004ee5dc2e85ef0e384002752ee1782ff871c2001399770be7e9e42440017404f8b936af212200099827c5b85a78c954000a19957382d01078c954005ce,
0xcaf07e0d8040390c80ec037530040f410b4307511c77b1a6c0d3c1ad8b08e9f071a770ba9d42f2730be0003817435a1acbbb8290e91c5e85a14001ee780e13e089c9875996071af84f8c61389d0092822362a0fb6a00d2c6023286264b78c628a0145282695e0fc1b0080721901d806ea60081e8216860ea238ef4f62e93e0e3,
0x91b0001c0ba1ad0d65ddc105a4664e88cc520b4d500fb84022d400ccc006f70009cbc05650c4c94500a0d8040390c80ec037530040f410b4307511c778000e05d0d686b2eee084f85a02c914672431f8904a18004908f92354b1822f644b61638182c61b0ab0111a80199781c85000713e04ee081170a16a298cbaac15852826,
0xdbe028e082d27c1c69dc2ea750bc9cc2f8a504d2bc1fb430740003817435a1acbb8180e570408cbd032e141835108922429d590c0c744e42013443514c1e36ec6c66c8717a02002003104918608051d0c38cbd4a0242800389f0b4924078a504d2bc1fa3f26e0d8040390c80ec037530040f410b4307511c7780700643c0071f,
0xb830296fc2490f00002002007007c7c1524618200c4130e32e0147454a0242800389f0380d8040390c80ec030a504d2bc1fa3f26e0f410b4307511c77a4901fd4c010000e05d0d686b03013a3104f274465af01c6a807da801999408a600379780aca189928a017a98020006b41b89f0380925d01813c01da7363142126c5362,
0x8500001c0ba0a106e1a80f8010da1003581861c65dc18146ee0a6a5012b7e126d983b14001c4f81c06c020528260721901e82195e0fd2480f076019a183a2de31a238efea6008bc9270001c0ba1ad0301cae081197a065c28236a2112c68e0ab21818e9326402caae1604f4109aa01f98016ee28157123d8bb8182f249cb78c6,
0xd282f48407a0020080240580512450c9783d238e48075ce1c9700394bd04ec744a3190f92e453b270a331c5b007006c6c21cbb0d6c54334b512cdf4145b90aadfc2bdbb140e1c0bdc3094c5c2937b0916dc485b3076c3c52753019c7c0e9aa04a68c374b11086b40c1a50df2cc461a70e12dc4f9a90e32fc361af0c6294134af,
0x86d6a01dacd1ab6ae6b9a78356963c1a38d392e2b1a98874f838cbb0c44ee4393a90d4e6431c4088b26d92c585490e0bec39a0b06686c490bb0a37ec087b0d8004bc9276ee0a5bc845b6a22dc0858b7a2a5c1814b7e125c5832b8e2181d80628a015958eb708044b79d56408fe1215520c4d105993a4a5f61009a21a4a487800,
0x87297a09d8e8946321f25c8a764e146638b600e00d8d8439761ad8a86696a259be828b72155bf857b76281c3817b861298b8526f6122db890b660ed878a4ea60338f81d354094d186e962210d681834a1be5988c34e1c25b89f3521c65f86c35e18c5282695e140000702e82841b81f09c4e80493d2fc4fcc2c6209e504c735e,
0xb51480908a08400124fc6614111a908b8c541f64f4b8350068d3c1aa7c05c9049ca771689d45aa4714c4ec2758b08f5986546209f2186235e0ea9cc1f1770a69ec7027915d66818c880616301186a03e5e493b830296fc2494500a92407a101e8cac7580200802405805124e100896f3aa50c97a3f26e0f48e39201d738725c0,
0x8946321f25c8a764e146638b600e00f8f81d63610e5d86b62a19a5a8966fa0a2dc8556fe15edd8a070e05ee184a62e149bd848b6e242d983b61e290d50253461ba5888435a060d286f966230d387096e27cd487197e1b0d786314a09a578500001c0ba0a10d60b83024602d560db24520b15446a4901e8fc9b800ea4c701e039,
0xc4c1064e8049410804fc30a431f49051ac5307355c3a13d2e0d401a34f06a9f0172771689d45ad8b08f2186235e0ea9cc1f1770a69ec7027915d66818c880616301197924ee042c5bd152e0c0a5bf09251402b2b1d600802009016014493840225bcea94325e0e00403703e0ec037530180f48e39201d738725c00e52f413b1d,
0x8a4e3e074d502535e18dc38173521c5c1814702161bf85734e1c1be8286f6120d286f6f2114d186e14a09a638b6b8612a5f86cb7e1265d86bb7a2a65c8a7b762825b89fb721565a896b6e2425988cb6a22e58884b660ee578502f249cd68180001c0ba0a103e034b99092e225642a3990257ec4238b0843da61026901ce280de,
0xa7c1c65d86227721c9d486a73218e204458b0a921c17d892176146fd810f61b00086b05c0e00403703e50c97b2047e0f48e16f3ab090aab9201c4189a5ce1c8e1008d282f482cc9dc00e48407a5252fb0804d4bd04e0080210d2525140283b00c0144931d12802405f5301843c00007006c9c28b1b086c643e3170a4c543330f,
0x80eb9c040020040124c98e02764019e6003721e00003803e3e0740192b35472c4f00735e18c5284b9782f8d681814207e290618bc578000702e89f49f96e0720b8493270a2c6c21cc71552ec125ca0c56f80a38e6cae082a00013e6ac02d8bb2e1b4170092762449f86127a0f4a09428922c2298398ae675a288e69e0d5a9887,
0x81e72403ae701007601ba980c21a4a4020040124c98e02764019e6003721e00003803e3e0740192b35472c4f00735e18c5284b9782f8d681814207e2c8db0001c0ba03c4fa4fdbe02e0c4e386e5cb155248824c60a25d806b261245cc1c171078c6c5c48c0581a80086d05d6591858a06ad68adb4e0725e493b8802b7100f392,
0x9aa396278039af0c629425cbc17c6b40c0a103e000381746fa0a06216f44c5dc7ec8705f21458c831fc000bc17462edf9c03820da0bc2bb7e1fd6ec4ec821fb2d8293161a90684b90a0144244d9071510644f3152e85d8069730705c44ac8c4832043286c0029ed2006b06d6443fb550b80d80403905c5bcea97924ee200adc4,
0x96e0789f49e86b05e3d8bb9e02de1aa401e192c164350010da0bdc1814702161bf857b7e092de8a1b762765d0439701f25b0526343098c36662c3520f15d83878e0d0972140288489b20e2a20c89e62a19a5a889b700a0bc927710056e201e72403ae701021a4a4020040124c98e02764019e6003721e00003803e3e0740192b,
0x92b35472cd78632de755be82872403ae701013c01c5284b9782f8d681814207c000702e80f13e93d05e2a20c89e20c0298a8c0216574848f190257e0f8c2b0843d8d8b86901cda70390700201b85c2ec035aa07f2e60e0b883cb200da4602c710056e201e72403ae701089840e2903d8b21f8001782e82804f90e07443002b7c,
0x8280d8004000702e81a8bb8350aedf87f5bb13b2087ecb60a4c586a41a12e4280510913641c5441913cc54ba17601a5cc1c48c4829ed205910fed542e0360100e439b4921e5c44ad851bf2043286c0021ac17c590fd1308197924ee200adc403c0ec03753018434948040080249931c04ec8033cc006e43c00007007c7c0e803,
0x807007c7c0e8032566a8e59af0c65bceab7d050e48075ce020278038a50972f05f1ad0302840f8000e05d0350140aedf87f5bb13b2087ecb60a4c586a41a12e4280510913641c5441913cc54ba27b174434948040080249931c04ec8033cc006e43c00007007c7c0e8032566a8e589e00e6bc318a50972f05f1ad0302840fb7d,
0x82c710056e201e2f249cb79d56fa0a1c900eb9c040350142864bd1f937ea60338f81d35472c4f00735e18c5284b9782f85081f35a060000702e80f09d27d02c146638aa64c24ae506263610dc708597609249108b7c050b900d7043d8bb8352e2256408650d8004bc927710056e201e0080100493263809d900679800dc87800,
0x89e00e29425cbc17c6b40c0a103e000381740780283a5560acd3c5c31a22884434d270d0c7c49c8b16763847838010d48c70371f6d401a24602c91482a432a49047745511a5000493d05e4fc1703b00c51402a4901e01002009264c7013b200cf3001b90f00001c0180325763011b8402370009b872cc5d8069730705c41e48c,
0x80a21226c838a88322798a8c090257ec210f6901cc1c00806e13e3184e89820c9d0162864bc1d806ea6030869290080100493263809d900679800dc8780000e00f8f81d0064acd51cb35e18daf06d4f838cbb00d2e60e0b883c9180b0bc9272de755be8284ee2053a880b200d9c4015b880793983eb340c43501472403ae7010,
0x8802e60e0b883c4e60fac80369180b2cd031b1808c350142de755be82861e1300200428a01404932ea60308780000e00d8e0270064af8f81d724039950a271005590067708044d51cbb9c04265022b8807a60037b8004c4f00735e18c5284b9782f85081f35a060bc9270001c0ba00a0e95582b34f170c686124619f078ae90a,
0xb270a2c6c21b190f8c54331aa04a6bd211a90e269c381a50de68c374bc0e531c5b4bf0d92ec35cb914f2dc4fcb512d2cc464b11082800709f02770408b1c26002405f1f03401c0db0f098001c200535802c258a400f2f05f00013c6b05000e0124ec451430ee4f4a21412404fc73c5509a0f0053500689f07197601a9dc40a75,
0x80f28a0141d8066a0065a982d6964e1a38ab68a2bda183a88e3bca1899ea60080280b9622125988c96e27e5f86c9781c85001013e04ee08110001c1c21ad0160fda183a95c098d600e14801c0007013c2800800714a0985081295e0fda183a35802ea599749203fa980ce3e0680381b61e1304f813b820440007070801405894,
0x87298e2da5f86c9761ae5c8a796e27e5a8969662325888495e1405001013e04ee08110001c1c200b0124fca093b12313db7c496dd549b6d4c6d84f452b166d6c41b544b6d306db44156cf5391790c134c48e74211380200210f00001c01b1c0c1c7c1500310556022246182c38cb8360108fc9b94131d528090390c80f410a49,
0x80064e1459198b63e3b18e027640729578bf0064af8f81d97e0ce6187db8c0c9c507a91c28e638aab94189c70850d8004358309121064910a14a12e5e02b13c0405084ab8405dc316e70802cba00a0001c0d580012801c01b0f148c9c28b1b086c643e3150ccc7013f1f03a6a8129ad0166bd211a90e269c381a50de68c374bc,
0x82614801c4f82b97a004000a035a005b8c893305e05e3840237000989e00ed400c8a50961c0000001406b65e801000e1005974014000380000100e43203b00c0dc0e03d1d2d0c1d7530046b0129ab0006bdb81a33e269cf81a53de6a4f74bf067328114c006f2f01589e020284255c202ee18b70002ea1c1c28002d40249910f,
0x8010012cc05884140004004b10140ec500010016cc04850140004004af00e01cd680100028000809282de89fb7927ade09db778cadd81b008072dd6b41696c2dd1963732864bd2480f28a0141d8069327f0d511307a4d7a9b727281e155962552584bc0bcba02e6660b7b8807ae001313c03838000000280d600707ed0c62cae,
0xcaf00e000d58051771e8048002ea0589347a012000b981524b1e8048002e20509247a012000b78130f21c0003770120023d0090c62940880035e04438cbf020000d48100e12dc0700034e03837cb3016000d280b0dd2c40500034602814db3012001bb80904d2bc0380014a044360a00020025f81013e2800080096e038460a0,
0x8123580145000168601c0054a0020862380668601c0003d00c03fa98020009240404695e01cd6005000d0c038ef3580140044700c008d6005001d4c0102535e044d481034e038d280b346028d58050006b0028080722b41b8f7a9665e239d107a4d52480f28a0141d806684080bc098ea6031878a4e3e074380008f4024ba816,
0x8060060080380101200000000007c7c0080000e004fb0700005d802800012000152460020038f80101a5bc0997302a5c40a17502c5e4038002ec0144130e00a000018021829240423f0055280080048c004742490108fc0154a0020000280626fd4c0103d00c0011f8022811e804b4300e000bc8070411e804b4300e00187005,
0x402005]

def c_P : List Nat := c_P_0

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat : ¬ FormulaSat F :=
  checkW_sound F c_K 11 c_P (by decide +kernel)

theorem lower_3 : ∀ t : ℕ, HasCircuitSize 4 fn3 t → 5 ≤ t :=
  size_of_unsat2 4 4 fn3 rows (by decide) unsat

theorem lower_2 : ∀ t : ℕ, HasCircuitSize 5 fn2 t → 6 ≤ t :=
  essential_drop ⟨0, by decide⟩ true fn2 fn3
    (by decide)
    (rowVec 5 14) (rowVec 5 15) (by decide) (by decide)
    (rowVec 4 0) (rowVec 4 7) (by decide)
    5 lower_3

theorem lower_1 : ∀ t : ℕ, HasCircuitSize 6 fn1 t → 7 ≤ t :=
  essential_drop ⟨0, by decide⟩ true fn1 fn2
    (by decide)
    (rowVec 6 38) (rowVec 6 39) (by decide) (by decide)
    (rowVec 5 0) (rowVec 5 15) (by decide)
    6 lower_2

theorem lower_0 : ∀ t : ℕ, HasCircuitSize 7 fn0 t → 8 ≤ t :=
  essential_drop ⟨0, by decide⟩ true fn0 fn1
    (by decide)
    (rowVec 7 60) (rowVec 7 61) (by decide) (by decide)
    (rowVec 6 0) (rowVec 6 30) (by decide)
    7 lower_1

def wit : PEqualNP.CircuitLowerBounds.Circuit := PEqualNP.CircuitLowerBounds.Circuit.mk [Gate.mk GateOp.and [2, 3], Gate.mk GateOp.and [4, 5], Gate.mk GateOp.and [7, 8], Gate.mk GateOp.or [6, 9], Gate.mk GateOp.and [1, 7], Gate.mk GateOp.and [0, 8], Gate.mk GateOp.or [11, 12], Gate.mk GateOp.and [10, 13]] 14

set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 fn0 8 :=
  ⟨wit, by simp [wit, FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_100002__k8

theorem PEqualNP.Outside.V_meta_100002__k8 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (311925935761687164673266299585349812224 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (311925935761687164673266299585349812224 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 8 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_100002__k8.upper, PEqualNP.Outside.V_meta_100002__k8.lower_0⟩
