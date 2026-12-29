module

public import LpCoarse.FixedSize

/-!
Tensorisation across columns and rows. Widths may vary from column to column.
Rows and columns are arbitrary finite types. No Gaussian or infinite-dimensional
approximation is needed for this statement.
-/

@[expose] public section
noncomputable section

namespace LpCoarse
open Finset

section Tensor

variable {I : Type}

theorem tensor (C : ℝ) (hC : 0 ≤ C) (X A P : I → ℝ) (hA : ∀ i, |X i| ≤ A i)
    (hP : ∀ i, |X i| * P i ≤ C * (A i - |X i|)) (s : Finset I) :
    |∏ i ∈ s, X i| * (∑ i ∈ s, P i) ≤ C * ((∏ i ∈ s, A i) - |∏ i ∈ s, X i|) := by
  classical
  have hc : ∀ i, 0 ≤ A i := fun i => (abs_nonneg _).trans (hA i)
  have hm : ∀ t : Finset I, |∏ i ∈ t, X i| ≤ ∏ i ∈ t, A i := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | @insert i t hi ih =>
      rw [prod_insert hi, prod_insert hi, abs_mul]
      exact mul_le_mul (hA i) ih (abs_nonneg _) (hc i)
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi, abs_mul, sum_insert hi]
    have h1 := mul_le_mul_of_nonneg_left (hP i) (abs_nonneg (∏ j ∈ s, X j))
    have h2 := mul_le_mul_of_nonneg_left ih (abs_nonneg (X i))
    have h3 := mul_nonneg hC (mul_nonneg (sub_nonneg.mpr (hA i)) (sub_nonneg.mpr (hm s)))
    linarith only [h1, h2, h3]

theorem prod_penalty (u : I → ℝ) (hu : ∀ i, |u i| = 1) (s : Finset I) :
    1 - (∏ i ∈ s, u i) ≤ ∑ i ∈ s, (1 - u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi]
    have ha : ∏ j ∈ s, u j ≤ 1 := (le_abs_self _).trans_eq (by simp [abs_prod, hu])
    have hb : u i ≤ 1 := (le_abs_self _).trans_eq (hu i)
    nlinarith

variable [Fintype I] [DecidableEq I]
variable {J Ω : I → Type} [∀ i, Fintype (J i)] [∀ i, Fintype (Ω i)]

def independent (z : ∀ i, Ω i → Cube (J i)) (w : ∀ i, Ω i) : Cube (Σ i, J i) :=
  fun p => z p.1 (w p.1) p.2

theorem weight_independent (z : ∀ i, Ω i → Cube (J i)) (s : Cube (Σ i, J i)) :
    weight (independent z) s =
      ∏ i, weight (z i) (fun j => s ⟨i, j⟩) := by
  unfold weight
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro w _
  rw [χ, Fintype.prod_sigma]
  rfl

theorem tensor_weight (z : ∀ i, Ω i → Cube (J i)) (s : Cube (Σ i, J i))
    (C : ℝ) (hC : 0 ≤ C) (P : I → ℝ)
    (hP : ∀ i, |weight (z i) (fun j => s ⟨i, j⟩)| * P i ≤
      C * (Fintype.card (Ω i) - |weight (z i) (fun j => s ⟨i, j⟩)|)) :
    |weight (independent z) s| * (∑ i, P i) ≤
      C * (Fintype.card (∀ i, Ω i) - |weight (independent z) s|) := by
  rw [weight_independent, Fintype.card_pi, Nat.cast_prod]
  exact tensor C hC _ _ P (fun i => weight_le _ _) hP univ

end Tensor

variable {D K : Type} [Fintype D] [DecidableEq D] [Fintype K] [DecidableEq K]
  {J : K → Type} [∀ k, Fintype (J k)] [∀ k, DecidableEq (J k)]

abbrev Position (D : Type) {K : Type} (J : K → Type) := Σ _ : D, Σ k, J k
abbrev Permutations (D : Type) {K : Type} (J : K → Type) :=
  D → ∀ k, Equiv.Perm (J k)

def noise (b : ∀ k, Cube (J k)) : Permutations D J → Cube (Position D J) :=
  independent (fun _ : D => independent (fun k => shuffle (b k)))

def negateRow (a : D) : Cube (Position D J) := fun p => decide (p.1 = a)

omit [DecidableEq K] [∀ k, DecidableEq (J k)] in
theorem χ_negateRow (s : Cube (Position D J)) (a : D) :
    χ s (negateRow a) = χ (fun j => s ⟨a, j⟩) (fun _ => true) := by
  rw [χ, Fintype.prod_sigma]
  trans ∏ d : D, if d = a then χ (fun j => s ⟨d, j⟩) (fun _ => true) else 1
  · apply prod_congr rfl
    intro d _
    by_cases h : d = a
    · simp [h, negateRow, χ]
    · simp [h, negateRow, sign]
  · rw [Fintype.prod_ite_eq']

theorem row_bound (b : ∀ k, Cube (J k)) (he : ∀ k, Even (Fintype.card (J k)))
    (α : ℝ) (hα : 0 < α) (ha : α ≤ 1 / 2)
    (hb : ∀ k, mass (b k) = α * Fintype.card (J k))
    (s : Cube (Σ k, J k)) :
    let z := independent (fun k => shuffle (b k))
    |weight z s| * (1 - χ s (fun _ => true)) ≤
      (2 / α) * (Fintype.card (∀ k, Equiv.Perm (J k)) - |weight z s|) := by
  let u : K → ℝ := fun k => χ (fun j => s ⟨k, j⟩) (fun _ => true)
  have hu : ∀ k, |u k| = 1 := fun _ => χ_abs _ _
  have hp : 1 - χ s (fun _ => true) ≤ ∑ k, (1 - u k) := by
    rw [χ, Fintype.prod_sigma]
    exact prod_penalty u hu univ
  exact (mul_le_mul_of_nonneg_left hp (abs_nonneg _)).trans
    (tensor_weight (fun k => shuffle (b k)) s _ (by positivity) _
      (fun k => one_entry _ _ (he k) _ hα ha (hb k)))

/-- The multiplier inequality for fixed numbers of flips in every entry. -/
theorem damping (b : ∀ k, Cube (J k)) (he : ∀ k, Even (Fintype.card (J k)))
    (α : ℝ) (hα : 0 < α) (ha : α ≤ 1 / 2)
    (hb : ∀ k, mass (b k) = α * Fintype.card (J k))
    (s : Cube (Position D J)) :
    |weight (noise b) s| * penalty negateRow s ≤
      (2 / α) * (Fintype.card (Permutations D J) - weight (noise b) s) := by
  have hC : 0 ≤ 2 / α := by positivity
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (sub_le_sub_left (le_abs_self (weight (noise b) s)) _) hC)
  unfold penalty noise
  apply tensor_weight _ _ _ hC
  intro a
  rw [χ_negateRow]
  exact row_bound b he α hα ha hb (fun j => s ⟨a, j⟩)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The manuscript's Walsh comparison, with a common denominator
`card (Permutations D J) * card (Cube (Position D J))` cleared.
`M` can be any bound for the absolute quadratic form on the unit ball,
expressed homogeneously. -/
theorem fixedSizeWalsh (b : ∀ k, Cube (J k)) (he : ∀ k, Even (Fintype.card (J k)))
    (α : ℝ) (hα : 0 < α) (ha : α ≤ 1 / 2)
    (hb : ∀ k, mass (b k) = α * Fintype.card (J k))
    (B : H →ₗ[ℝ] H →ₗ[ℝ] ℝ) (M : ℝ) (hB : ∀ v, |B v v| ≤ M * ‖v‖ ^ 2)
    (V : Cube (Position D J) → H) :
    |∑ a : D, ∑ w : Permutations D J,
      (energy B V (flip (noise b w) (negateRow a)) - energy B V (noise b w))| ≤
        (2 / α) * M * (∑ w : Permutations D J, ∑ x, ‖diff V (noise b w) x‖ ^ 2) :=
  walsh B M hB V _ _ _ (damping b he α hα ha hb)

end LpCoarse
