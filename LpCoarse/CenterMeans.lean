module

public import LpCoarse.CenterGeometry

/-!
# Conditional averages on the original sign cubes

Swapping a fresh single column with that column of a uniform array gives
an involution. This identifies the one-column average in the construction
with a conditional average on the actual array, even after freezing a prefix.
-/

@[expose] public section
noncomputable section

namespace LpCoarse.Center
open Finset Filter
open scoped ENNReal Topology

variable {d k : ℕ} {m : Fin k → ℕ} {q : ℝ≥0∞} [Fact (1 ≤ q)]

def cols (g : Cube (Grid d m)) (i : Fin k) : Bits d (m i) :=
  fun a l => g ⟨a,i,l⟩

def replace (i : Fin k) (b : Bits d (m i)) (g : Cube (Grid d m)) : Cube (Grid d m) :=
  fun p => Function.update (cols g) i b p.2.1 p.1 p.2.2

lemma cols_replace (i : Fin k) (b : Bits d (m i)) (g : Cube (Grid d m)) :
    cols (replace i b g) = Function.update (cols g) i b := rfl

lemma pack_replace (i : Fin k) (b : Bits d (m i)) (g : Cube (Grid d m)) :
    pack (replace i b g) = Function.update (pack g) i ⟨m i,b⟩ := by
  funext l
  change Sigma.mk (m l) (cols (replace i b g) l) = _
  rw [cols_replace]
  by_cases h : l = i
  · subst l
    rw [Function.update_self,Function.update_self]
  · rw [Function.update_of_ne h,Function.update_of_ne h]
    rfl

lemma replace_freeze {j : ℕ} (i : Fin k) (hi : j ≤ i.val)
    (b : Bits d (m i)) (g x : Cube (Grid d m)) :
    freeze j g (replace i b x) = replace i b (freeze j g x) := by
  funext p
  rcases p with ⟨a,l,u⟩
  by_cases h : l = i
  · subst l
    simp [freeze,replace,not_lt.mpr hi]
  · simp only [replace,freeze,Function.update_of_ne h,cols]

def swap (i : Fin k) (p : Cube (Grid d m) × Bits d (m i)) :
    Cube (Grid d m) × Bits d (m i) :=
  (replace i p.2 p.1,cols p.1 i)

lemma swap_twice (i : Fin k) : Function.Involutive (swap (d := d) (m := m) i) := by
  rintro ⟨g,b⟩
  change (replace i (cols g i) (replace i b g),cols (replace i b g) i) = (g,b)
  rw [cols_replace, Function.update_self]
  apply Prod.ext
  · change replace i (cols g i) (replace i b g) = g
    unfold replace
    change (fun p : Grid d m =>
      Function.update (Function.update (cols g) i b) i (cols g i) p.2.1 p.1 p.2.2) = g
    rw [Function.update_idem, Function.update_eq_self]
    rfl
  · rfl

theorem avg_replace {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (i : Fin k) (f : Cube (Grid d m) → V) :
    average (fun x => average (fun b : Bits d (m i) => f (replace i b x))) = average f := by
  let G := Cube (Grid d m)
  let C := Bits d (m i)
  let e : Equiv.Perm (G × C) := (swap_twice i).toPerm
  let h := fun p : G × C =>
    (Fintype.card G : ℝ)⁻¹ • ((Fintype.card C : ℝ)⁻¹ • f p.1)
  have eq := Equiv.sum_comp e h
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at eq
  calc
    _ = ∑ x : G, ∑ b : C, h (e (x,b)) := by
      unfold average
      simp only [smul_sum]
      rfl
    _ = ∑ x : G, ∑ b : C, h (x,b) := eq
    _ = average f := by
      apply sum_congr rfl
      intro x _
      unfold h
      rw [← smul_sum]
      exact congrArg (fun v : V => (Fintype.card G : ℝ)⁻¹ • v) (average_const (ι := C) (f x))

def projectL (q : ℝ≥0∞) [Fact (1 ≤ q)] (t : Finset ℕ) : SeqSpace q →ₗ[ℝ] FinitePart q t where
  toFun := project t
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

lemma project_avg {I : Type} [Fintype I] (t : Finset ℕ) (f : I → SeqSpace q) :
    project t (average f) = average (fun i => project t (f i)) := by
  change projectL q t (average f) = average (fun i => projectL q t (f i))
  simp only [average,map_sum,map_smul]

omit [Fact (1 ≤ q)] in
lemma PointLimit.projected {x : ℕ → SeqSpace q} {y : SeqSpace q} (h : PointLimit x y)
    (t : Finset ℕ) : Tendsto (fun n => project t (x n)) atTop (𝓝 (project t y)) := by
  have hs : Tendsto (fun n (i : t) => x n i.val) atTop (𝓝 (fun i : t => y i.val)) :=
    tendsto_pi_nhds.mpr fun i => h _
  exact ((PiLp.continuous_toLp q (fun _ : t => ℝ)).tendsto _).comp hs

def cond (j : ℕ) (g : Cube (Grid d m)) (t : Finset ℕ)
    (f : State d k → SeqSpace q) : FinitePart q t :=
  average (fun x => project t (f (pack (freeze j g x))))

theorem cond_blend {j : ℕ} (i : Fin k) (hi : j ≤ i.val)
    (g : Cube (Grid d m)) (t : Finset ℕ) (f : State d k → SeqSpace q) :
    cond j g t (blend f i (m i)) = cond j g t f := by
  have h := avg_replace i (fun x => project t (f (pack (freeze j g x))))
  simp only [replace_freeze i hi, pack_replace] at h
  unfold cond blend
  simp only [project_avg]
  exact h

end LpCoarse.Center
