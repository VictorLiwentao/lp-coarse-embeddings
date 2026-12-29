module

public import LpCoarse.Forcing
public import LpCoarse.Sharpness
public import Mathlib.Data.Nat.Pairing

/-! Realization of the fixed-size tests in the genuine sequence space ℓp(ℓ₂). -/

@[expose] public section
noncomputable section

namespace LpCoarse
open Finset
open scoped ENNReal

abbrev Mixed (p : ℝ≥0∞) := lp (fun _ : ℕ => SeqSpace 2) p

section Scatter

variable {I E : Type} [Fintype I] [NormedAddCommGroup E]

/-- Place a finite list of vectors into prescribed sequence coordinates. -/
def scatter (p : ℝ≥0∞) (ι : I ↪ ℕ) (f : I → E) : lp (fun _ : ℕ => E) p :=
  ∑ i, lp.single (E := fun _ : ℕ => E) p (ι i) (f i)

theorem scatter_apply (p : ℝ≥0∞) (ι : I ↪ ℕ) (f : I → E) (i : I) :
    scatter p ι f (ι i) = f i := by
  classical
  rw [scatter, lp.coeFn_sum, Finset.sum_apply, sum_eq_single i]
  · exact lp.single_apply_self _ _ _
  · intro j _ h
    exact lp.single_apply_ne _ _ _ (ι.injective.ne h.symm)
  · simp

theorem scatter_zero (p : ℝ≥0∞) (ι : I ↪ ℕ) (f : I → E) (n : ℕ)
    (hn : n ∉ univ.image ι) : scatter p ι f n = 0 := by
  rw [scatter, lp.coeFn_sum, Finset.sum_apply]
  exact sum_eq_zero fun i _ => lp.single_apply_ne _ _ _
    (fun h => hn (mem_image.mpr ⟨i,mem_univ _,h.symm⟩))

theorem scatter_dist (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 0 < p.toReal)
    (ι : I ↪ ℕ) (f g : I → E) :
    dist (scatter p ι f) (scatter p ι g) ^ p.toReal =
      ∑ i, dist (f i) (g i) ^ p.toReal := by
  rw [dist_eq_norm, lp.norm_rpow_eq_tsum hp, tsum_eq_sum (s := univ.image ι)]
  · rw [sum_image ι.injective.injOn]
    simp only [lp.coeFn_sub, Pi.sub_apply, scatter_apply, dist_eq_norm]
  · intro n hn
    simp [scatter_zero p ι _ n hn, Real.zero_rpow hp.ne']

end Scatter

variable {d k : ℕ} {m : Fin k → ℕ} {S α : ℝ}

abbrev Grid (d : ℕ) (m : Fin k → ℕ) :=
  Position (Fin d) (fun i => Fin (m i))

/-- Column addresses do not depend on any widths. -/
def address (m : Fin k → ℕ) : (Σ i, Fin (m i)) ↪ ℕ where
  toFun j := Nat.pair j.1.val j.2.val
  inj' := by
    rintro ⟨i,j⟩ ⟨i',j'⟩ h
    have h' := congrArg Nat.unpair h
    simp only [Nat.unpair_pair, Prod.mk.injEq] at h'
    have hi : i = i' := Fin.ext h'.1
    subst i'
    rw [show j = j' from Fin.ext h'.2]

def amp (S : ℝ) (k m : ℕ) : ℝ := Real.sqrt (S / (4 * k * m))

def row (S : ℝ) (m : Fin k → ℕ) (g : Cube (Grid d m)) (a : Fin d) : SeqSpace 2 :=
  scatter 2 (address m) fun j => amp S k (m j.1) * sign true (g ⟨a,j⟩)

def array (p : ℝ≥0∞) (S : ℝ) (m : Fin k → ℕ) (g : Cube (Grid d m)) : Mixed p :=
  scatter p Fin.valEmbedding (row S m g)

theorem sign_distance (a : ℝ) (x y : Bool) :
    dist (a * sign true (x ^^ y)) (a * sign true x) ^ 2 =
      4 * a ^ 2 * (if y then (1:ℝ) else 0) := by
  rw [Real.dist_eq, sq_abs]
  cases x <;> cases y <;> simp [sign] <;> ring

theorem row_distance (hS : 0 ≤ S) (hk : 0 < k) (hm : ∀ i, 0 < m i)
    (g z : Cube (Grid d m)) (a : Fin d) {u : ℝ}
    (hu : ∀ i, mass (fun j : Fin (m i) => z ⟨a,i,j⟩) = u * m i) :
    dist (row S m (flip g z) a) (row S m g a) ^ 2 = S * u := by
  have he := scatter_dist 2 (by norm_num) (address m)
    (fun j => amp S k (m j.1) * sign true (flip g z ⟨a,j⟩))
    (fun j => amp S k (m j.1) * sign true (g ⟨a,j⟩))
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, flip, sign_distance] at he
  apply he.trans
  rw [Fintype.sum_sigma]
  trans ∑ _ : Fin k, S * u / k
  · apply sum_congr rfl
    intro i _
    unfold mass at hu
    dsimp only
    rw [← mul_sum, hu, amp, Real.sq_sqrt (by positivity)]
    have hi := hm i
    field_simp
  · simp
    field_simp

theorem array_distance (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 0 < p.toReal)
    (hS : 0 ≤ S) (hk : 0 < k) (hm : ∀ i, 0 < m i)
    (g z : Cube (Grid d m)) (u : Fin d → ℝ)
    (hu : ∀ a i, mass (fun j : Fin (m i) => z ⟨a,i,j⟩) = u a * m i) :
    dist (array p S m (flip g z)) (array p S m g) ^ p.toReal =
      ∑ a, (S * u a) ^ (p.toReal / 2) := by
  rw [array, array, scatter_dist p hp]
  apply sum_congr rfl
  intro a _
  rw [← row_distance hS hk hm g z a (hu a), ← Real.rpow_two, ← Real.rpow_mul dist_nonneg]
  congr 1
  ring

theorem mass_complement {I : Type} [Fintype I] (x : Cube I) :
    mass (fun i => x i ^^ true) = Fintype.card I - mass x := by
  rw [eq_sub_iff_add_eq, mass, mass, ← sum_add_distrib]
  trans ∑ _ : I, (1:ℝ)
  · apply sum_congr rfl
    intro i _
    cases x i <;> simp
  · simp

variable (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 0 < p.toReal)
  (hS : 0 ≤ S) (hk : 0 < k) (hm : ∀ i, 0 < m i)
  (b : ∀ i, Cube (Fin (m i))) (hb : ∀ i, mass (b i) = α * m i)
  (w : Permutations (Fin d) (fun i => Fin (m i))) (g : Cube (Grid d m))

include hp hS hk hm hb in
theorem near_distance :
    dist (array p S m (flip g (noise b w))) (array p S m g) ^ p.toReal =
      d * (S * α) ^ (p.toReal / 2) := by
  rw [array_distance p hp hS hk hm _ _ (fun _ => α)]
  · simp
  · intro a i
    exact (shuffle_mass (b i) (w a i)).trans (hb i)

include hp hS hk hm hb in
theorem far_distance (a : Fin d) :
    dist (array p S m (flip g (flip (noise b w) (negateRow a)))) (array p S m g) ^ p.toReal =
      (S * (1-α)) ^ (p.toReal / 2) + (d-1 : ℝ) * (S * α) ^ (p.toReal / 2) := by
  rw [array_distance p hp hS hk hm _ _ (fun c => if c = a then 1-α else α)]
  · let x := (S * (1-α)) ^ (p.toReal / 2)
    let y := (S * α) ^ (p.toReal / 2)
    trans ∑ c : Fin d, ((if c = a then x-y else 0) + y)
    · apply sum_congr rfl
      intro c _
      by_cases h : c = a <;> simp [h,x,y]
    · rw [sum_add_distrib]
      simp only [sum_ite_eq', mem_univ, ite_true, sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul, x, y]
      ring
  · intro c i
    have hx := (shuffle_mass (b i) (w c i)).trans (hb i)
    by_cases h : c = a
    · rw [ite_eq_left h]
      have hc := mass_complement (shuffle (b i) (w c i))
      rw [Fintype.card_fin, hx] at hc
      simp only [flip, negateRow, h, decide_true]
      subst c
      apply hc.trans
      ring
    · simp only [flip, negateRow, h, decide_false, Bool.xor_false, ite_false]
      exact hx

end LpCoarse
