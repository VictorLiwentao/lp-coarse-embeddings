module

public import LpCoarse.CenterLimit

/-!
# Backward construction of the centers

A column includes its own width. This gives one countable space for all
width choices and permits simultaneous subsequences before any widths
are fixed. A state can contain unused columns after the current prefix.
-/

@[expose] public section
noncomputable section

namespace LpCoarse.Center
open Finset Filter
open scoped ENNReal Topology

abbrev Bits (d w : ℕ) := Fin d → Fin w → Bool
abbrev Column (d : ℕ) := Σ w, Bits d w
abbrev State (d k : ℕ) := Fin k → Column d

variable {d k : ℕ} {q : ℝ≥0∞} [Fact (1 ≤ q)]

def Same (i : Fin k) (x y : State d k) : Prop := ∀ l, l ≠ i → x l = y l

def Agree (j : ℕ) (x y : State d k) : Prop := ∀ i, i.val < j → x i = y i

def Step (f : State d k → SeqSpace q) (D : ℝ) : Prop :=
  ∀ (i : Fin k) (x y), Same i x y → dist (f x) (f y) ≤ D

structure Good (f : State d k → SeqSpace q) (j : ℕ) (B D : ℝ) : Prop where
  bdd : ∀ x, ‖f x‖ ≤ B
  step : Step f D
  agree : ∀ x y, Agree j x y → f x = f y

def blend (f : State d k → SeqSpace q) (i : Fin k) (w : ℕ) (x : State d k) :=
  average fun b : Bits d w => f (Function.update x i ⟨w,b⟩)

def Allowed (n : ℕ) (m : ℕ → ℕ) : Prop :=
  Tendsto m atTop atTop ∧ ∀ u, 0 < m u ∧ Even (m u) ∧ n ∣ m u

lemma allowed_base {n : ℕ} (hn : 0 < n) :
    Allowed n (fun u => n * (2 * (u+1))) := by
  refine ⟨tendsto_atTop_mono ?_ tendsto_id, ?_⟩
  · intro u
    change u ≤ n * (2 * (u+1))
    exact le_trans (by omega : u ≤ 2 * (u+1)) (Nat.le_mul_of_pos_left _ hn)
  · intro u
    exact ⟨by positivity, (even_two_mul _).mul_left _, dvd_mul_right _ _⟩

variable {B D : ℝ} {n : ℕ}

lemma eliminate (hn : 0 < n) (i : Fin k) {f : State d k → SeqSpace q}
    (hf : Good f (i.val + 1) B D) :
    ∃ (m : ℕ → ℕ) (g : State d k → SeqSpace q), Allowed n m ∧ Good g i.val B D ∧
      (∀ x, dist (f x) (g x) ≤ D) ∧
      ∀ x, PointLimit (fun u => blend f i (m u) x) (g x) := by
  let a := fun u => n * (2 * (u+1))
  have ha : Allowed n a := allowed_base hn
  have hb (u : ℕ) (x : State d k) : ‖blend f i (a u) x‖ ≤ B :=
    average_norm fun _ => hf.bdd _
  obtain ⟨φ,g,hφ,hg,hl⟩ := diagonal (fun u => blend f i (a u)) hb
  refine ⟨a ∘ φ,g,⟨ha.1.comp hφ.tendsto_atTop,fun u => ha.2 _⟩,⟨hg,?_,?_⟩,?_,hl⟩
  · intro l x y hxy
    apply (hl x).dist_le (hl y)
    intro u
    apply average_dist
    intro b
    apply hf.step l
    intro r hr
    by_cases e : r = i
    · simp [e]
    · simp only [Function.update_of_ne e, hxy r hr]
  · intro x y hxy
    have e (u : ℕ) : blend f i (a (φ u)) x = blend f i (a (φ u)) y := by
      unfold blend
      congr 1
      funext b
      apply hf.agree
      intro l hl'
      by_cases p : l = i
      · simp [p]
      · rw [Function.update_of_ne p, Function.update_of_ne p]
        exact hxy l (by have := Fin.val_ne_of_ne p; omega)
    have he := hl x
    simp_rw [e] at he
    exact he.unique (hl y)
  · intro x
    have hv : PointLimit (fun _ => f x) (f x) := fun _ => tendsto_const_nhds
    apply hv.dist_le (hl x)
    intro u
    conv_lhs => lhs; rw [← average_const (ι := Bits d (a (φ u))) (f x)]
    apply average_dist
    intro b
    apply hf.step i
    intro l h
    rw [Function.update_of_ne h]

/-- At each stage only the data at or above j have been assigned. -/
structure Tower (f : State d k → SeqSpace q) (j n : ℕ) (B D : ℝ) where
  c : ℕ → State d k → SeqSpace q
  m : ℕ → ℕ → ℕ
  last : c k = f
  valid : ∀ l, j ≤ l → l ≤ k → Good (c l) l B D
  widths : ∀ i : Fin k, j ≤ i.val → Allowed n (m i.val)
  inc : ∀ i : Fin k, j ≤ i.val → ∀ x, dist (c (i.val+1) x) (c i.val x) ≤ D
  lim : ∀ i : Fin k, j ≤ i.val → ∀ x,
    PointLimit (fun u => blend (c (i.val+1)) i (m i.val u) x) (c i.val x)

theorem tower (hn : 0 < n) {f : State d k → SeqSpace q}
    (hf : Good f k B D) (j : ℕ) (hj : j ≤ k) : Nonempty (Tower f j n B D) := by
  induction hj using Nat.decreasingInduction with
  | self =>
    exact ⟨⟨fun _ => f, fun _ _ => 0, rfl, fun l h h' => le_antisymm h h' ▸ hf,
      fun i hi => by omega, fun i hi => by omega, fun i hi => by omega⟩⟩
  | of_succ j hj ih =>
    obtain ⟨H⟩ := ih
    obtain ⟨m,g,hm,hg,hi,hl⟩ := eliminate hn (⟨j,hj⟩ : Fin k)
      (H.valid (j+1) le_rfl hj)
    refine ⟨⟨Function.update H.c j g,Function.update H.m j m,
      by rw [Function.update_of_ne hj.ne', H.last],?_,?_,?_,?_⟩⟩
    · intro l h h'
      rcases h.eq_or_lt with e|e
      · subst l; simpa using hg
      · rw [Function.update_of_ne e.ne']
        exact H.valid _ e h'
    · intro i h
      rcases h.eq_or_lt with e|e
      · subst j; simpa using hm
      · rw [Function.update_of_ne e.ne']
        exact H.widths i e
    · intro i h
      rw [Function.update_of_ne (by omega : i.val + 1 ≠ j)]
      rcases h.eq_or_lt with e|e
      · subst j; rw [Function.update_self]; exact hi
      · rw [Function.update_of_ne e.ne']
        exact H.inc i e
    · intro i h
      rw [Function.update_of_ne (by omega : i.val + 1 ≠ j)]
      rcases h.eq_or_lt with e|e
      · subst j; rw [Function.update_self, Function.update_self]; exact hl
      · rw [Function.update_of_ne e.ne', Function.update_of_ne e.ne']
        exact H.lim i e

end LpCoarse.Center
