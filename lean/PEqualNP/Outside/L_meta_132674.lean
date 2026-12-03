import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132674_aux
open PEqualNP.CircuitLowerBounds
abbrev R := List.Forall₂ (fun (x y : Bool) => x = true → y = true)
theorem atWire {x y : List Bool} (h : R x y) (i : Nat) : x.getD i false = true → y.getD i false = true := by
  induction h generalizing i with
  | nil => simp
  | cons eq _ ih =>
    cases i with
    | zero => exact eq
    | succ j => exact ih j

theorem extend {x y : List Bool} {u v : Bool} (h : R x y) (e : u = true → v = true) :
    R (x ++ [u]) (y ++ [v]) := by
  induction h with
  | nil => exact .cons e .nil
  | cons p _ ih => exact .cons p ih

def val (w : List Bool) (g : Gate) := g.op.eval (g.inputs.map fun i => w.getD i false)
def step (w : List Bool) (g : Gate) := w ++ [val w g]
def plus (g : Gate) := g.op = .and ∨ g.op = .or
theorem stepMono {g : Gate} {x y : List Bool} (p : plus g) (h : R x y) : R (step x g) (step y g) := by
  apply extend h
  rcases p with e | e
  · simp [val,e,GateOp.eval]
    exact fun H i hi => atWire h i (H i hi)
  · simp [val,e,GateOp.eval]
    intro i hi v
    exact ⟨i,hi,atWire h i v⟩

theorem foldMono (gs : List Gate) (ok : ∀ g ∈ gs, plus g) {x y : List Bool} (h : R x y) :
    R (gs.foldl step x) (gs.foldl step y) := by
  induction gs generalizing x y with
  | nil => exact h
  | cons g gs ih => exact ih (fun k hk => ok k (by simp [hk])) (stepMono (ok g (by simp)) h)

def cnt (gs : List Gate) := (gs.filter fun g => @decide (g.op = GateOp.not) (lineDegreeGateOpDecEq _ _)).length
theorem before (gs : List Gate) (basis : ∀ g ∈ gs, plus g ∨ g.op = .not) (small : cnt gs ≤ 1)
    {a b c d : List Bool} (ab : R a b) (bc : R b c) (cd : R c d) :
    R (gs.foldl step a) (gs.foldl step b) ∨ R (gs.foldl step c) (gs.foldl step d) := by
  induction gs generalizing a b c d with
  | nil => exact Or.inl ab
  | cons g gs ih =>
    have tailok : ∀ k ∈ gs, plus k ∨ k.op = .not := fun k hk => basis k (by simp [hk])
    by_cases hn : g.op = .not
    · have z : (gs.filter fun k => @decide (k.op = GateOp.not) (lineDegreeGateOpDecEq _ _)) = [] := by
        simp [cnt,hn] at small
        simpa using small
      have pos : ∀ k ∈ gs, plus k := by
        intro k hk
        apply (tailok k hk).resolve_right
        intro hv
        have mem : k ∈ gs.filter (fun k => @decide (k.op = GateOp.not) (lineDegreeGateOpDecEq _ _)) := by simp [hk,hv]
        simp [z] at mem
      cases e : g.inputs with
      | nil =>
        exact Or.inl (foldMono gs pos (extend ab (by simp [val,hn,e,GateOp.eval])))
      | cons i is =>
        by_cases hb : b.getD i false = true
        · have hc := atWire bc i hb
          exact Or.inr (foldMono gs pos (extend cd (by simp only [val,hn,e,List.map_cons,GateOp.eval,List.headD_cons,hc]; simp)))
        · exact Or.inl (foldMono gs pos (extend ab (by simp only [val,hn,e,List.map_cons,GateOp.eval,List.headD_cons,Bool.eq_false_iff.mpr hb]; simp)))
    · have p := (basis g (by simp)).resolve_right hn
      exact ih tailok (by simpa [cnt,hn] using small) (stepMono p ab) (stepMono p bc) (stepMono p cd)

def input (m : Nat) (i : Fin 6) := m.testBit i.val
end PEqualNP.Outside.L_meta_132674_aux

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_132674 : ∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  (∀ x : Fin 6 → Bool, C.eval (List.ofFn x) =
    (18373747496742354949 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x)) →
  2 ≤ PEqualNP.NotBracket.notCount C := by
  intro C legal fit
  by_contra! h
  have small : PEqualNP.Outside.L_meta_132674_aux.cnt C.gates ≤ 1 := by change PEqualNP.NotBracket.notCount C ≤ 1; omega
  have basis : ∀ g ∈ C.gates, PEqualNP.Outside.L_meta_132674_aux.plus g ∨ g.op = .not := by
    intro g hg
    have v := (legal g hg).1
    simpa only [Set.mem_insert_iff,Set.mem_singleton_iff,PEqualNP.Outside.L_meta_132674_aux.plus,or_assoc] using v
  let inp := PEqualNP.Outside.L_meta_132674_aux.input
  have ab : PEqualNP.Outside.L_meta_132674_aux.R (List.ofFn (inp 0)) (List.ofFn (inp 1)) := by repeat' constructor <;> decide
  have bc : PEqualNP.Outside.L_meta_132674_aux.R (List.ofFn (inp 1)) (List.ofFn (inp 19)) := by repeat' constructor <;> decide
  have cd : PEqualNP.Outside.L_meta_132674_aux.R (List.ofFn (inp 19)) (List.ofFn (inp 23)) := by repeat' constructor <;> decide
  rcases PEqualNP.Outside.L_meta_132674_aux.before C.gates basis small ab bc cd with p | p
  · have obs := PEqualNP.Outside.L_meta_132674_aux.atWire p C.output
    change C.eval (List.ofFn (inp 0)) = true → C.eval (List.ofFn (inp 1)) = true at obs
    rw [fit,fit] at obs
    exact (by decide +kernel : ¬ _) obs
  · have obs := PEqualNP.Outside.L_meta_132674_aux.atWire p C.output
    change C.eval (List.ofFn (inp 19)) = true → C.eval (List.ofFn (inp 23)) = true at obs
    rw [fit,fit] at obs
    exact (by decide +kernel : ¬ _) obs
