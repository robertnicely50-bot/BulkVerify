import Mathlib
import BulkVerify.Constants
import BulkVerify.Dyad
import BulkVerify.Planck

/-!
# Constructs of 9–10 December 2026: the 12D transform, the deformed light cone, the lithography
# sequence and the twelve-axis diagram (refereed 2026-12-10)

The four construct notes in `../constructs/` are not part of the manuscript. This module checks the parts of them that are
mathematics, in the corrected form the referee report (`../constructs/REFEREE-2026-12-10.md`) proposes as Proposition 14
("transform, then project"). Each section names the note it checks.

**What it does not do.** It does not check the readings (the observer is time; the transform is the reveal; compaction
etches meaning), the Cartan (KAK) decomposition of `SO(10,2)`, which is cited, or any claim about a physical apparatus.
-/

namespace BulkVerify.Constructs

open Real Matrix

/-! ## 1. The boost (Lorentz note): it keeps the interval, and rapidities add within one plane -/

/-- the boost with rapidity `φ` on `(ct, x)` -/
noncomputable def boost (φ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![cosh φ, -sinh φ; -sinh φ, cosh φ]

/-- The boost keeps `(ct)² − x²`: the light cone is invariant and only the axes tilt. -/
theorem boost_keeps_interval (φ ct x : ℝ) :
    (cosh φ * ct - sinh φ * x) ^ 2 - (-sinh φ * ct + cosh φ * x) ^ 2 = ct ^ 2 - x ^ 2 := by
  linear_combination (ct ^ 2 - x ^ 2) * Real.cosh_sq_sub_sinh_sq φ

/-- In one plane, boosts compose by adding rapidities, so they commute. -/
theorem boost_add (a b : ℝ) : boost a * boost b = boost (a + b) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [boost, Matrix.mul_apply, Fin.sum_univ_two, cosh_add, sinh_add] <;> ring

/-! ## 2. Boosts in different directions do not commute, and their product is not a pure boost

Coordinates `(t, x, y)`, metric `diag(1, −1, −1)`, and the exact point `cosh φ = 5/4`, `sinh φ = 3/4` on the hyperbola. -/

/-- the boost along `x` -/
def Bx : Matrix (Fin 3) (Fin 3) ℚ := !![5/4, 3/4, 0; 3/4, 5/4, 0; 0, 0, 1]
/-- the boost along `y` -/
def By : Matrix (Fin 3) (Fin 3) ℚ := !![5/4, 0, 3/4; 0, 1, 0; 3/4, 0, 5/4]
/-- the Minkowski metric in `2 + 1` -/
def eta : Matrix (Fin 3) (Fin 3) ℚ := !![1, 0, 0; 0, -1, 0; 0, 0, -1]

/-- both are Lorentz transformations: `Bᵀ η B = η` -/
theorem Bx_By_lorentz : Bxᵀ * eta * Bx = eta ∧ Byᵀ * eta * By = eta := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [Bx, By, eta, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num

/-- Lorentz note, condition 2: boosts in different directions do not commute. -/
theorem boosts_do_not_commute : (Bx * By) 1 2 = 9 / 16 ∧ (By * Bx) 1 2 = 0 := by
  constructor
  · simp [Bx, By, Matrix.mul_apply, Fin.sum_univ_three]; norm_num
  · simp [Bx, By, Matrix.mul_apply, Fin.sum_univ_three]

/-- A pure boost is a symmetric matrix; the product of the two is not, so it is a boost combined with a rotation. -/
theorem product_not_symmetric : (Bx * By) 1 2 ≠ (Bx * By) 2 1 := by
  simp [Bx, By, Matrix.mul_apply, Fin.sum_univ_three]

/-- `SO(10,2)` has `12·11/2 = 66` parameters: 45 spatial rotations, 20 boosts (10 directions × 2 times) and 1 rotation
between the two times. One rapidity per spatial direction is 10, half the boosts. -/
theorem so_10_2_parameters :
    12 * 11 / 2 = 66 ∧ 10 * 9 / 2 = 45 ∧ 10 * 2 = 20 ∧ 2 * 1 / 2 = 1 ∧ 45 + 20 + 1 = 66 ∧ 10 < 20 := by decide

/-! ## 3. The sign flip (Lorentz note): a reflection is not a rotation; the half-turn flips both times; the phase reaches π -/

/-- rotation by `θ` in the `(t₁, t₂)` plane -/
noncomputable def rot (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![cos θ, -sin θ; sin θ, cos θ]
/-- flipping the second time only -/
def flipT2 : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]

theorem rot_det (θ : ℝ) : (rot θ).det = 1 := by
  rw [rot, Matrix.det_fin_two_of]; linear_combination Real.cos_sq_add_sin_sq θ

theorem flipT2_det : flipT2.det = -1 := by rw [flipT2, Matrix.det_fin_two_of]; norm_num

/-- No rotation of the two-time plane flips only the second time: every rotation has determinant 1, the flip −1. -/
theorem no_rotation_flips_one_time (θ : ℝ) : rot θ ≠ flipT2 := by
  intro h; have := rot_det θ; rw [h, flipT2_det] at this; norm_num at this

/-- The half-turn flips both times. -/
theorem half_turn_flips_both : rot π = -1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rot]

/-- The continuous version: at the transit time `t = πħ/ΔE` of Eq. (7′), the relative phase `e^{−iΔE t/ħ}` is −1. -/
theorem phase_flips_at_transit {ΔE ħ : ℝ} (hE : ΔE ≠ 0) (hħ : ħ ≠ 0) :
    Complex.exp (-(((ΔE * (π * ħ / ΔE) / ħ : ℝ) : ℂ) * Complex.I)) = -1 := by
  have : ΔE * (π * ħ / ΔE) / ħ = π := by field_simp
  rw [this, Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num

/-! ## 4. Transform, then project (Lorentz note, condition 3) -/

section Project
variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- Two events overlap in the view `P ∘ Λ` exactly when their difference lies in what the view discards. -/
theorem overlap_iff_kernel (P : V →ₗ[K] W) (Λ : V ≃ₗ[K] V) (u v : V) :
    P (Λ u) = P (Λ v) ↔ u - v ∈ (LinearMap.ker P).comap (Λ : V →ₗ[K] V) := by
  rw [Submodule.mem_comap, LinearMap.mem_ker, LinearEquiv.coe_coe, map_sub, map_sub, sub_eq_zero]

/-- An invertible transform changes WHICH directions the view hides, never HOW MANY: with `Dyad.kernel_dim`, eight. -/
theorem hidden_count_conserved [FiniteDimensional K V] (P : V →ₗ[K] W) (Λ : V ≃ₗ[K] V) :
    Module.finrank K (LinearMap.ker (P ∘ₗ (Λ : V →ₗ[K] V))) = Module.finrank K (LinearMap.ker P) := by
  rw [LinearMap.ker_comp, Submodule.comap_equiv_eq_map_symm, LinearEquiv.finrank_map_eq]

end Project

/-! ## 5. Reconstruction from 4D views (light-cone note, Part B) -/

/-- Fewer than `N/d` views of dimension `d` cannot tell every pair of `N`-dimensional configurations apart. In 12D that is
three four-dimensional views, or six flat (`d = 2`) sheets. -/
theorem views_needed {d k N : ℕ} (h : d * k < N) (view : (Fin N → ℝ) →ₗ[ℝ] (Fin k → Fin d → ℝ)) :
    ∃ u v, u ≠ v ∧ view u = view v := by
  have hk : LinearMap.ker view ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by simp [Module.finrank_pi_fintype]; rw [mul_comm k d]; omega)
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  exact ⟨w, 0, hw0, by simpa using hw⟩

/-- Three views suffice in 12D: blocks of four coordinates reconstruct the configuration. -/
theorem three_views_suffice :
    Function.Injective (fun (x : Fin (3 * 4) → ℝ) (j : Fin 3) (i : Fin 4) => x (finProdFinEquiv (j, i))) := by
  intro x y h; funext m
  obtain ⟨⟨j, i⟩, rfl⟩ := finProdFinEquiv.surjective m
  exact congrFun (congrFun h j) i

/-! ## 6. The deformed light cone (light-cone note, Part A); `c = 1` -/

/-- Unconstrained, the 4D shadow of the `(10,2)` null cone is everything: for every brane distance `r` and time `t`, timelike
or spacelike, some hidden distance `h` and second time `t₂` complete a null vector. -/
theorem shadow_is_everything (r t : ℝ) : ∃ h t₂ : ℝ, r ^ 2 + h ^ 2 = t ^ 2 + t₂ ^ 2 := by
  rcases le_total (t ^ 2) (r ^ 2) with hle | hle
  · exact ⟨0, √(r ^ 2 - t ^ 2), by rw [Real.sq_sqrt (by linarith)]; ring⟩
  · exact ⟨√(t ^ 2 - r ^ 2), 0, by rw [Real.sq_sqrt (by linarith)]; ring⟩

/-- The slope formula of A.4, with `w = Σ_{i≥2} dx_i²`. -/
theorem slope_formula {dt₁ dt₂ dx₁ w : ℝ} (h1 : dt₁ ≠ 0) (hnull : dx₁ ^ 2 + w = dt₁ ^ 2 + dt₂ ^ 2) :
    (dx₁ / dt₁) ^ 2 = 1 + (dt₂ / dt₁) ^ 2 - w / dt₁ ^ 2 := by
  field_simp; linarith

/-- The time arm and the space arms can cancel: a null direction with nonzero hidden components can project to exactly 45°,
so the deformation does not grow with the number of acting arms. -/
theorem arms_can_cancel : ∃ dt₂ w : ℝ, dt₂ ≠ 0 ∧ w ≠ 0 ∧ 1 + dt₂ ^ 2 - w = 1 := ⟨1, 1, by norm_num⟩

/-- With the hidden space at zero and the second time held at `τ`, the shadow is the hyperboloid `r² − t² = τ²`: it lies
outside the cone (`t < r`), by at most `τ` (`r − t ≤ τ`), with every local slope below 1. -/
theorem rounded_tip {t τ r : ℝ} (hτ : 0 < τ) (ht : 0 ≤ t) (hr : 0 ≤ r) (h : r ^ 2 = t ^ 2 + τ ^ 2) :
    r ^ 2 - t ^ 2 = τ ^ 2 ∧ t < r ∧ r - t ≤ τ ∧ t / r < 1 := by
  have htr : t < r := by nlinarith
  refine ⟨by linarith, htr, by nlinarith, ?_⟩
  rw [div_lt_one (by linarith)]; exact htr

/-- With `ℓ_min` from Eq. (19) (52.8–52.9 μm), the early arrival `(ℓ_min/L)²/2` is 1.39–1.40e-5 at 1 cm and
1.39–1.40e-9 at 1 m. -/
theorem early_arrival :
    (1.39e-5 : ℝ) < (lmin / 0.01) ^ 2 / 2 ∧ (lmin / 0.01) ^ 2 / 2 < 1.40e-5 ∧
    (1.39e-9 : ℝ) < (lmin / 1) ^ 2 / 2 ∧ (lmin / 1) ^ 2 / 2 < 1.40e-9 := by
  obtain ⟨h1, h2⟩ := lmin_bounds
  have lo : (528e-7 : ℝ) ^ 2 < lmin ^ 2 := by nlinarith
  have hi : lmin ^ 2 < (529e-7 : ℝ) ^ 2 := by nlinarith
  have e1 : (lmin / 0.01) ^ 2 / 2 = lmin ^ 2 * 5000 := by ring
  have e2 : (lmin / 1) ^ 2 / 2 = lmin ^ 2 / 2 := by ring
  rw [e1, e2]; refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num at lo hi ⊢ <;> linarith

/-! ## 7. The lithography sequence: a halved grating period doubles the sine of the first order -/

/-- At step `k` the period is `d₀/2^k` and the first-order sine is `2^k λ/d₀`. The side spots of different steps are
distinct (strictly increasing), and they exist only while `2^k λ ≤ d₀`. The centre spot (sine 0) never moves. -/
theorem side_spots_distinct {wl d₀ : ℝ} (hwl : 0 < wl) (hd : 0 < d₀) {j k : ℕ} (hjk : j < k) :
    0 < 2 ^ j * wl / d₀ ∧ 2 ^ j * wl / d₀ < 2 ^ k * wl / d₀ := by
  refine ⟨by positivity, div_lt_div_of_pos_right ?_ hd⟩
  exact mul_lt_mul_of_pos_right (pow_lt_pow_right₀ (by norm_num) hjk) hwl

/-- Steps `0..K` give `K + 1` readings; with the fixed centre counted once, `2(K + 1) + 1 = 2K + 3` distinct spots, not
`3(K + 1)`. For the note's three readings (`K = 2`): 7 distinct spots, not 9. -/
theorem lithography_count (K : ℕ) : 2 * (K + 1) + 1 = 2 * K + 3 ∧ 2 * (2 + 1) + 1 = 7 ∧ 3 * (2 + 1) = 9 := by omega

/-! ## 8. The twelve-axis diagram -/

/-- The count `(3 + 1) + 6 + (1 + 1)`, read as 10 space and 2 time, is `(10,2)`. Read as the note writes it, with both pole
axes as times, `4 + 6 + 2` gives `(9, 3)`. -/
theorem twelve_axis_count : (3 + 6 + 1, 1 + 1) = (10, 2) ∧ (3 + 6, 1 + 2) ≠ (10, 2) := by decide

/-- The note's table: `√(1 − 1/x)` at `x = r/r_s = 10, 2, 1.1, 1.01`. -/
theorem lapse_table :
    ((0.9486 : ℝ) < √(1 - 1 / 10) ∧ √(1 - 1 / 10) < 0.9487) ∧
    ((0.7071 : ℝ) < √(1 - 1 / 2) ∧ √(1 - 1 / 2) < 0.7072) ∧
    ((0.3015 : ℝ) < √(1 - 1 / 1.1) ∧ √(1 - 1 / 1.1) < 0.3016) ∧
    ((0.0995 : ℝ) < √(1 - 1 / 1.01) ∧ √(1 - 1 / 1.01) < 0.0996) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · apply bounds_of_pow (n := 2) (by norm_num) (Real.sqrt_nonneg _) (by norm_num) (by norm_num) <;>
    · rw [Real.sq_sqrt (by norm_num)]; norm_num

/-! ## 9. The container (Robert, 2026-12-10): the bulk as a 12D hollow sphere holding the entangled pair a, b -/

/-- If the two SECTORS at the 50/50 split each held half the energy (`½E₀ = ½E₁`), the gap would vanish and the dyad would
not cycle at all (`Dyad.cycle_iff_gap`). So "a holds half the energy of everything" while a and b oscillate fixes a and b
as the two SIDES of the dyad, where the split is exact outcome by outcome (`Dyad.total_is_twice_one_side`). -/
theorem equal_sector_shares_stop_the_cycle {ħ : ℝ} (hħ : 0 < ħ) {E₀ E₁ : ℝ} (h : (1 / 2 : ℝ) * E₀ = 1 / 2 * E₁) :
    ∀ t, Dyad.R (1 / 2) (1 / 2) E₀ E₁ ħ t = 1 :=
  (Dyad.cycle_iff_gap hħ _ _ _ _).mpr (by rw [show E₁ = E₀ by linarith]; ring)

/-- Every transformation that keeps the metric `η` keeps each shell `η(X, X) = const`. With `η = diag(−1, −1, 1, …, 1)` on
`ℝ¹²`, the shell `η(X, X) = −R²` is anti-de Sitter space AdS₁₁, so the orientation group `SO(10,2)` of (14b) maps the
"hollow sphere" to itself. -/
theorem orientation_keeps_the_shell {n : ℕ} (η Λ : Matrix (Fin n) (Fin n) ℝ) (hΛ : Λᵀ * η * Λ = η) (X : Fin n → ℝ) :
    (Λ *ᵥ X) ⬝ᵥ (η *ᵥ (Λ *ᵥ X)) = X ⬝ᵥ (η *ᵥ X) := by
  rw [Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, Matrix.vecMul_vecMul,
    ← Matrix.mul_assoc, hΛ, ← Matrix.dotProduct_mulVec]

/-! ## 10. Robert's second answers (2026-12-10): the time floor, and the shell's thickness -/

/-- The time floor (4.6 (a), chosen): over a far-away interval `Δt` a clock at `r` completes `α(r)Δt/τ_ℓ` ticks, with
`α = √(1 − r_s/r)`. Writing `f = τ_ℓ/Δt`, it completes less than one tick exactly inside `r_s/(1 − f²)`: there time is
compacted below its floor, and since `α` depends only on `r`, the ticks return on the way out. -/
theorem time_floor_threshold {rs r f : ℝ} (hrs : 0 < rs) (hr : rs < r) (hf0 : 0 < f) (hf1 : f < 1) :
    √(1 - rs / r) < f ↔ r < rs / (1 - f ^ 2) := by
  have hr0 : 0 < r := hrs.trans hr
  have hg : 0 < 1 - f ^ 2 := by nlinarith
  rw [Real.sqrt_lt' hf0, lt_div_iff₀ hg, show (1 - rs / r < f ^ 2) ↔ (1 - f ^ 2 < rs / r) by
    constructor <;> intro h <;> linarith, lt_div_iff₀ hr0, mul_comm]

/-- The two floors are one floor: the time floor `τ_ℓ/Δt` read over `Δt = 2r_s/c`, the hole's inverse surface gravity,
is the length floor `ℓ_min/(2r_s)` of 4.6 (b). -/
theorem floors_agree {lmin c rs : ℝ} (hc : c ≠ 0) (hrs : rs ≠ 0) : (lmin / c) / (2 * rs / c) = lmin / (2 * rs) := by
  field_simp

/-- The shell's thickness is a duration. On the shell `η(X, X) = −R²` the outward step to the shell of radius `R + w` is
along `X` itself, and its `η`-length is `−w²`: timelike. A thickness `ℓ_min` is therefore one tick, `τ_ℓ = ℓ_min/c`. -/
theorem shell_thickness_is_timelike {n : ℕ} (η : Matrix (Fin n) (Fin n) ℝ) {R w : ℝ} (hR : 0 < R) (X : Fin n → ℝ)
    (hX : X ⬝ᵥ (η *ᵥ X) = -R ^ 2) :
    (((R + w) / R) • X - X) ⬝ᵥ (η *ᵥ (((R + w) / R) • X - X)) = -w ^ 2 := by
  have hd : ((R + w) / R) • X - X = (w / R) • X := by
    rw [← one_smul ℝ X, smul_smul, ← sub_smul, one_smul]; congr 1; field_simp; ring
  rw [hd, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, hX, smul_eq_mul, smul_eq_mul]
  field_simp

/-- The (10,2) metric with the two times first. -/
def eta12 : Matrix (Fin 12) (Fin 12) ℝ := Matrix.diagonal fun i => if (i : ℕ) < 2 then -1 else 1

/-- The shell has one time. At the point `R·e₀` the directions along the shell are those with no `e₀` part, and on them
`η` has ten space signs and one time sign: the shell is AdS₁₁, signature (10,1). The second time is the shell's normal, so
nothing on the shell propagates in it (Prop. 12(7)). -/
theorem shell_has_one_time {R : ℝ} (hR : R ≠ 0) (v : Fin 12 → ℝ) :
    ((R • Pi.single 0 1 : Fin 12 → ℝ) ⬝ᵥ (eta12 *ᵥ v) = 0 ↔ v 0 = 0) ∧
    (v 0 = 0 → v ⬝ᵥ (eta12 *ᵥ v) = -v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 + v 4 ^ 2 + v 5 ^ 2 + v 6 ^ 2 + v 7 ^ 2 + v 8 ^ 2 +
      v 9 ^ 2 + v 10 ^ 2 + v 11 ^ 2) := by
  constructor
  · simp [eta12, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_succ, hR]
  · intro h0
    simp [eta12, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_succ, h0]
    ring

/-! ## 11. Robert's answer on sides (2026-12-10): a, b and the bulk; the branches depend on the orientation -/

/-- An orientation acting on both objects, `U` on a and `V` on b, on a joint state `ψ(i, j)`. -/
def both {n : ℕ} (U V : Matrix (Fin n) (Fin n) ℂ) (ψ : Fin n × Fin n → ℂ) : Fin n × Fin n → ℂ :=
  fun ij => ∑ k, ∑ l, U ij.1 k * V ij.2 l * ψ (k, l)

/-- The even pair: every branch `|k⟩_a |k⟩_b` with the same weight `c`. -/
def evenPair {n : ℕ} (c : ℂ) : Fin n × Fin n → ℂ := fun ij => if ij.1 = ij.2 then c else 0

/-- At the even split, every orientation `U` on a (with its mirror `Ū` on b) leaves the pair exactly as it was, in any
dimension `n`. So no orientation is preferred: each one shows an equally valid set of `n` branches. -/
theorem every_orientation_keeps_the_even_pair {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) (c : ℂ) : both U (U.map star) (evenPair c) = evenPair c := by
  funext ⟨i, j⟩
  have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp hU) i) j
  simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply] at h
  simp only [both, evenPair, Matrix.map_apply, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [← Finset.sum_mul, h]
  split_ifs <;> simp

/-- Away from the even split the branches are fixed. Rotating the pair with weights `a, b` by `θ` mixes the branches by
`(a − b) sin θ cos θ`; it vanishes for every `θ` exactly when `a = b`. -/
theorem only_the_even_split_has_no_preferred_branches {a b : ℝ} :
    (∀ θ, (rot θ * Matrix.diagonal ![a, b] * (rot θ)ᵀ) 0 1 = 0) ↔ a = b := by
  have key : ∀ θ, (rot θ * Matrix.diagonal ![a, b] * (rot θ)ᵀ) 0 1 = (a - b) * sin θ * cos θ := by
    intro θ; simp [rot, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct, Matrix.diagonal_apply]; ring
  simp only [key]
  constructor
  · intro h
    have h4 := h (π / 4)
    rw [Real.sin_pi_div_four, Real.cos_pi_div_four] at h4
    have : (√2 / 2) * (√2 / 2) = (1 / 2 : ℝ) := by
      rw [div_mul_div_comm, Real.mul_self_sqrt (by norm_num)]; norm_num
    nlinarith [this]
  · rintro rfl θ; ring

/-! ## 12. Robert's account of superposition (2026-12-10): a meets the horizon, the budget cascades and returns -/

/-- a meets the horizon b, modelled as a controlled flip: `(α|0⟩ + β|1⟩)|0⟩ ↦ α|00⟩ + β|11⟩`. The result is a product of a
state of a and a state of b exactly when `αβ = 0`. So the meeting entangles a superposition, and nothing else: a definite a
leaves the pair unentangled. -/
theorem interaction_entangles_only_a_superposition (α β : ℂ) :
    (∃ u v : Fin 2 → ℂ, ∀ i j, (if i = j then ![α, β] i else 0) = u i * v j) ↔ α * β = 0 := by
  constructor
  · rintro ⟨u, v, h⟩
    have h00 := h 0 0; have h11 := h 1 1; have h01 := h 0 1; have h10 := h 1 0
    simp at h00 h11 h01 h10
    rw [h00, h11]
    rcases h01 with h' | h' <;> simp [h']
  · intro h
    rcases mul_eq_zero.mp h with rfl | rfl
    · exact ⟨![0, 1], ![0, β], by intro i j; fin_cases i <;> fin_cases j <;> simp⟩
    · exact ⟨![1, 0], ![α, 0], by intro i j; fin_cases i <;> fin_cases j <;> simp⟩

/-- An endless cascade can live on a finite budget. If a keeps half and each nested horizon keeps half of what reaches it
and passes on the rest, the shares `1/2, 1/4, 1/8, …` of infinitely many levels add up to exactly the whole. -/
theorem halving_cascade_closes : HasSum (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1)) 1 := by
  have h := hasSum_geometric_two' (1 : ℝ)
  convert h using 1
  funext k; rw [pow_succ]; field_simp; rw [← mul_pow]; norm_num

/-- The orientation sets what can be found, not which outcome occurs. Measuring a along the direction at angle `θ` gives
the first outcome with probability `p₀cos²θ + p₁sin²θ`; at the even split that is `1/2` for every orientation. -/
theorem orientation_does_not_pick_the_outcome (θ : ℝ) : (1 / 2 : ℝ) * cos θ ^ 2 + 1 / 2 * sin θ ^ 2 = 1 / 2 := by
  linear_combination (1 / 2 : ℝ) * Real.cos_sq_add_sin_sq θ

/-! ## 13. Robert's timeless return (2026-12-10): the bulk holds the whole history at once -/

/-- One joint step: advance a clock inside by one reading (cyclically) and evolve the system by `U`. -/
def jointStep {n : ℕ} {V : Type*} (U : V → V) (Ψ : Fin (n + 1) → V) : Fin (n + 1) → V := fun t => U (Ψ (t - 1))

/-- The history `Ψ(t) = Uᵗ ψ₀` lists the system's state at every reading `t` of a clock inside. If the history closes
(`U^(n+1) ψ₀ = ψ₀`; the cyclic clock is this toy's simplification), the joint step leaves it unchanged. As a whole nothing
happens and there is no rate, while at each reading the system has its own state, so a rate exists only relative to a
clock inside (Page & Wootters, the manuscript's [6]). -/
theorem history_is_still {n : ℕ} {V : Type*} (U : V → V) (ψ₀ : V) (h : U^[n + 1] ψ₀ = ψ₀) :
    jointStep U (fun t : Fin (n + 1) => U^[t.val] ψ₀) = fun t => U^[t.val] ψ₀ := by
  funext t
  simp only [jointStep]
  rw [Fin.coe_sub_one]
  split_ifs with ht
  · subst ht; rw [← Function.iterate_succ_apply' U n ψ₀, h]; rfl
  · have h0 : t.val ≠ 0 := fun h0 => ht (Fin.ext h0)
    rw [← Function.iterate_succ_apply' U, Nat.succ_eq_add_one, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr h0)]

/-! ## 14. Robert's popping construct (2026-12-10): out here, in there, and all levels together -/

/-- In ordinary space the pop slows with distance. Across a barrier the tunnelling gap falls as `Δ₀e^{−κL}` (WKB), so the
transfer time `πħ/gap` of (7′) grows strictly with the distance `L`. Distance drops out only where the gap is set locally
(Prop. 4). -/
theorem tunnelling_slows_with_distance {Δ₀ ħ κ : ℝ} (hΔ : 0 < Δ₀) (hħ : 0 < ħ) (hκ : 0 < κ) :
    StrictMono fun L : ℝ => π * ħ / (Δ₀ * Real.exp (-(κ * L))) := by
  intro a b hab
  have : Real.exp (-(κ * b)) < Real.exp (-(κ * a)) := Real.exp_lt_exp.mpr (by nlinarith)
  apply div_lt_div_of_pos_left (by positivity) (by positivity)
  exact mul_lt_mul_of_pos_left this hΔ

/-- All levels oscillate together when they are equally spaced. With `E_k = E₀ + kΔ`, at `T = 2πħ/Δ` every level's phase
equals the ground level's, so the whole state returns at once. -/
theorem equal_spacing_returns_together {E₀ Δ ħ : ℝ} (hΔ : Δ ≠ 0) (hħ : ħ ≠ 0) (k : ℕ) :
    Complex.exp (-(((E₀ + k * Δ) * (2 * π * ħ / Δ) / ħ : ℝ) : ℂ) * Complex.I) =
      Complex.exp (-((E₀ * (2 * π * ħ / Δ) / ħ : ℝ) : ℂ) * Complex.I) := by
  have h : ((E₀ + k * Δ) * (2 * π * ħ / Δ) / ħ : ℝ) = E₀ * (2 * π * ħ / Δ) / ħ + k * (2 * π) := by
    field_simp
  rw [h, Complex.ofReal_add, neg_add, add_mul, Complex.exp_add]
  have h1 : Complex.exp (-((k * (2 * π) : ℝ) : ℂ) * Complex.I) = 1 := by
    rw [show (-((k * (2 * π) : ℝ) : ℂ) * Complex.I) = ((-(k : ℤ) : ℤ) : ℂ) * (2 * π * Complex.I) by push_cast; ring]
    exact Complex.exp_int_mul_two_pi_mul_I _
  rw [h1, mul_one]

/-- Gravity is strong in the bulk and diluted on our side. If gravity spreads through `n` extra dimensions of size `R`
(Arkani-Hamed, Dimopoulos & Dvali, the manuscript's [3]), the force goes as `1/r^(n+2)` below `R` and as `1/(Rⁿr²)` above.
Below `R` it is stronger than the diluted law. -/
theorem gravity_is_stronger_below_the_floor {k r R : ℝ} {n : ℕ} (hk : 0 < k) (hr : 0 < r) (hrR : r < R) (hn : 0 < n) :
    k / (R ^ n * r ^ 2) < k / r ^ (n + 2) := by
  apply div_lt_div_of_pos_left hk (by positivity)
  rw [pow_add]
  exact mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hrR hr.le hn.ne') (by positivity)

/-! ## 15. Robert's sphere picture (2026-12-10): an even number of dimensions, and the shell's common rhythm -/

/-- In an odd number of dimensions every rotation keeps some direction still: `det(A − 1) = −det(A − 1)`. So no odd sphere
can turn with every direction moving. -/
theorem odd_rotation_keeps_an_axis {n : ℕ} (hn : Odd n) (A : Matrix (Fin n) (Fin n) ℝ) (hA : Aᵀ * A = 1)
    (hd : A.det = 1) : ∃ v : Fin n → ℝ, v ≠ 0 ∧ A *ᵥ v = v := by
  have hA' : A * Aᵀ = 1 := mul_eq_one_comm.mp hA
  have h1 : A - 1 = A * (1 - A)ᵀ := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, mul_sub, mul_one, hA']
  have h2 : (A - 1).det = -(A - 1).det := by
    conv_lhs => rw [h1]
    rw [Matrix.det_mul, hd, one_mul, Matrix.det_transpose, show (1 - A) = -(A - 1) by abel, Matrix.det_neg,
      Fintype.card_fin, hn.neg_one_pow, neg_one_mul]
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr (by linarith : (A - 1).det = 0)
  exact ⟨v, hv0, by rwa [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hv⟩

/-- An even number of dimensions lets the sphere turn as one. Read `ℝ²ᵏ` as `ℂᵏ` (for 12D, six planes; the complex
structure `J` of `Structure.even_of_complex_structure`). The turn `e^{iθ}` moves every direction at the same rate, keeps none
still, and brings every direction back at the same moment, `θ = 2π`. -/
theorem the_even_turn_moves_every_direction {k : ℕ} (θ : ℝ) (v : Fin k → ℂ) (hv : v ≠ 0) :
    Complex.exp (θ * Complex.I) • v = v ↔ ∃ m : ℤ, θ = m * (2 * π) := by
  constructor
  · intro h
    have h0 : (Complex.exp (θ * Complex.I) - 1) • v = 0 := by rw [sub_smul, one_smul, h, sub_self]
    rcases smul_eq_zero.mp h0 with h' | h'
    · obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp (sub_eq_zero.mp h')
      refine ⟨m, ?_⟩
      have := congrArg Complex.im hm
      simp at this
      linear_combination this
    · exact absurd h' hv
  · rintro ⟨m, rfl⟩
    rw [show ((m * (2 * π) : ℝ) : ℂ) * Complex.I = m * (2 * π * Complex.I) by push_cast; ring,
      Complex.exp_int_mul_two_pi_mul_I, one_smul]

/-- An even number of dimensions permits the common turn but does not force it: a 12D rotation has six independent rates.
Two planes turning at rates `1` and `r` with `r` irrational (for example `√2`) are never back together after the start. -/
theorem unequal_rates_never_return_together {r θ : ℝ} (hr : Irrational r)
    (h1 : Complex.exp (θ * Complex.I) = 1) (h2 : Complex.exp ((r * θ : ℝ) * Complex.I) = 1) : θ = 0 := by
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp h1
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h2
  have e1 : θ = m * (2 * π) := by have := congrArg Complex.im hm; simp at this; linear_combination this
  have e2 : r * θ = n * (2 * π) := by have := congrArg Complex.im hn; simp at this; linear_combination this
  by_contra hθ
  have hm0 : (m : ℝ) ≠ 0 := fun h0 => hθ (by rw [e1, h0, zero_mul])
  have hrm : r * m = n := by
    apply mul_right_cancel₀ (by positivity : (2 * π : ℝ) ≠ 0)
    rw [e1] at e2; linear_combination e2
  exact hr ⟨(n : ℚ) / m, by push_cast; rw [← hrm]; field_simp⟩

/-- The (10,2) shell keeps one rhythm for every mode. In global AdS a field's normal modes have `ωR = Δ + ℓ + 2n` (Avis,
Isham & Storey 1978), so after one turn of the two-time plane (`τ = 2π`) every mode carries the ground mode's phase: the
whole field returns at once. What supplies the common rhythm is the pair of times. -/
theorem ads_modes_return_together (Δ : ℝ) (ℓ n : ℕ) :
    Complex.exp (-(((Δ + ℓ + 2 * n) * (2 * π) : ℝ) : ℂ) * Complex.I) =
      Complex.exp (-((Δ * (2 * π) : ℝ) : ℂ) * Complex.I) := by
  have h : ((Δ + ℓ + 2 * n) * (2 * π) : ℝ) = Δ * (2 * π) + ((ℓ + 2 * n : ℕ) : ℝ) * (2 * π) := by push_cast; ring
  rw [h, Complex.ofReal_add, neg_add, add_mul, Complex.exp_add,
    show (-((((ℓ + 2 * n : ℕ) : ℝ) * (2 * π) : ℝ) : ℂ) * Complex.I) =
      ((-((ℓ + 2 * n : ℕ) : ℤ) : ℤ) : ℂ) * (2 * π * Complex.I) by push_cast; ring,
    Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-! ## 16. Robert's frozen picture (2026-12-11): where the oscillation starts, and why every direction keeps one rate -/

/-- Round forces one stiffness. Near the balance point, where gravity's squeeze and the dimensions' push cancel, the
push-pull has a stiffness matrix `H` (the curvature of the balance). If the object looks the same after swapping any two
directions and after reversing any one (true of a sphere, and already of a cube), then `H` is one number times the identity:
every direction has the same stiffness, so every direction oscillates at the same rate. -/
theorem round_forces_one_stiffness {n : ℕ} (H : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hflip : ∀ i, Matrix.diagonal (fun k => if k = i then (-1 : ℝ) else 1) * H =
      H * Matrix.diagonal (fun k => if k = i then (-1 : ℝ) else 1))
    (hswap : ∀ i j, H.submatrix (Equiv.swap i j) (Equiv.swap i j) = H) :
    H = H 0 0 • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) := by
  ext i j
  by_cases hij : i = j
  · subst hij
    have h := congrFun (congrFun (hswap i 0) i) i
    simp only [Matrix.submatrix_apply, Equiv.swap_apply_left] at h
    simp [Matrix.smul_apply, h]
  · have h := congrFun (congrFun (hflip i) i) j
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, ite_true, Ne.symm hij, ite_false] at h
    simp only [Matrix.smul_apply, Matrix.one_apply, hij, ite_false, smul_zero]
    linarith

/-- An even number of dimensions makes the return exact. With one rate `ω` in every direction, the levels are
`ħω(N + d/2)`: equally spaced, and in `d = 12` the ground level is six whole quanta. After one period `2π/ω` the whole state
returns with phase exactly 1 if and only if `d` is even; in an odd number of dimensions it returns with a sign. -/
theorem whole_turn_returns_exactly_iff_even (N d : ℕ) :
    Complex.exp (-((((N : ℝ) + d / 2) * (2 * π) : ℝ) : ℂ) * Complex.I) = 1 ↔ Even d := by
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨m, hm⟩
    have h := congrArg Complex.im hm
    simp at h
    have hπ : (2 * π : ℝ) ≠ 0 := by positivity
    have h2 : -((N : ℝ) + d / 2) = m := mul_right_cancel₀ hπ (by linear_combination h)
    have hd : ((d : ℤ) : ℝ) = ((2 * (-m - N) : ℤ) : ℝ) := by push_cast; linarith
    have hd' : (d : ℤ) = 2 * (-m - N) := by exact_mod_cast hd
    exact (Int.even_coe_nat d).mp ⟨-m - N, by omega⟩
  · rintro ⟨k, rfl⟩
    exact ⟨-((N : ℤ) + k), by push_cast; ring⟩

/-- The shell's point at global coordinates: the two-time pair `R cosh ρ (cos τ, sin τ)` and the space part `R sinh ρ Ω`. -/
noncomputable def frozenPoint (R ρ τ : ℝ) (Ω : Fin 12 → ℝ) : Fin 12 → ℝ := fun i =>
  if (i : ℕ) = 0 then R * cosh ρ * cos τ else if (i : ℕ) = 1 then R * cosh ρ * sin τ else R * sinh ρ * Ω i

/-- Freezing the oscillation fixes the shell's clock, the angle `τ` in the two-time plane. What is left is space at one
moment: a centre (`ρ = 0`), arms (`ρ`) in ten directions (`Ω`, a unit vector), and a rim as `ρ → ∞`. Every such point lies on
the shell, and the Poincaré radius `tanh(ρ/2)` draws all of it inside a flat round ball of radius 1, the rim never reached. -/
theorem frozen_shell_is_a_ball {R ρ τ : ℝ} (Ω : Fin 12 → ℝ) (h0 : Ω 0 = 0) (h1 : Ω 1 = 0) (hΩ : ∑ i, Ω i ^ 2 = 1) :
    frozenPoint R ρ τ Ω ⬝ᵥ (eta12 *ᵥ frozenPoint R ρ τ Ω) = -R ^ 2 ∧ tanh (ρ / 2) < 1 := by
  refine ⟨?_, Real.tanh_lt_one _⟩
  simp [Fin.sum_univ_succ, h0, h1] at hΩ
  simp [frozenPoint, eta12, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_succ]
  linear_combination (-R ^ 2 * cosh ρ ^ 2) * Real.sin_sq_add_cos_sq τ + (R ^ 2 * sinh ρ ^ 2) * hΩ - R ^ 2 * Real.cosh_sq ρ

/-! ## 23. Robert's count at the bulk (2026-12-13): energy is the measure, and the top of a tree holds it -/

/-- Under 12(8) a daughter holds at most the share `f` of its parent's content (report §22, the closed ledger). Along any
line of descent the content at depth `n` is then at most `fⁿ` times the root's. -/
theorem lineage_content_bound {f : ℝ} (hf : 0 ≤ f) (m : ℕ → ℝ) (h : ∀ k, m (k + 1) ≤ f * m k) (n : ℕ) :
    m n ≤ f ^ n * m 0 := by
  induction n with
  | zero => simp
  | succ k ih =>
    calc m (k + 1) ≤ f * m k := h k
      _ ≤ f * (f ^ k * m 0) := mul_le_mul_of_nonneg_left ih hf
      _ = f ^ (k + 1) * m 0 := by ring

/-- A line of descent falls below `b` at depth `n` once `fⁿ` times the root's bound is below `b`. -/
theorem lineage_below {f M b : ℝ} {n : ℕ} (hf : 0 ≤ f) (m : ℕ → ℝ) (h : ∀ k, m (k + 1) ≤ f * m k) (h0 : m 0 ≤ M)
    (hn : f ^ n * M < b) : m n < b :=
  lt_of_le_of_lt ((lineage_content_bound hf m h n).trans (mul_le_mul_of_nonneg_left h0 (pow_nonneg hf n))) hn

/-- Today's figures: `f• = 4×10⁻⁴` (Sicilia et al. 2022) and a root of at most `4.7×10²²` M☉ (12(4)). At depth 7 the content
is below the 2 M☉ floor, so no line of descent reaches depth 7. -/
theorem no_lineage_reaches_depth_seven (m : ℕ → ℝ) (h : ∀ k, m (k + 1) ≤ 4e-4 * m k) (h0 : m 0 ≤ 4.7e22) :
    m 7 < 2 := lineage_below (by norm_num) m h h0 (by norm_num)

/-- Even Muse's even split ends under the closed ledger: at `f = ½` no line of descent reaches depth 75. -/
theorem even_split_ends_by_depth_75 (m : ℕ → ℝ) (h : ∀ k, m (k + 1) ≤ 1 / 2 * m k) (h0 : m 0 ≤ 4.7e22) :
    m 75 < 2 := lineage_below (by norm_num) m h h0 (by norm_num)

/-- Counting by energy, as the bulk does (Robert, 2026-12-13). If each level of a tree holds at most `f` of the level
above (12(8)), the top interior holds at least `1 − f` of the tree's whole content, to any depth. -/
theorem top_holds_most {f : ℝ} (hf : 0 ≤ f) (c : ℕ → ℝ) (hc : ∀ d, 0 ≤ c d) (h : ∀ d, c (d + 1) ≤ f * c d) (n : ℕ) :
    (1 - f) * ∑ d ∈ Finset.range n, c d ≤ c 0 := by
  cases n with
  | zero => simp [hc 0]
  | succ n =>
    have e := Finset.sum_range_succ' c n
    have s1 : ∑ d ∈ Finset.range n, c (d + 1) ≤ f * ∑ d ∈ Finset.range n, c d := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun d _ => h d
    have s2 : ∑ d ∈ Finset.range n, c d ≤ ∑ d ∈ Finset.range (n + 1), c d := by
      rw [Finset.sum_range_succ]; linarith [hc n]
    have s3 := mul_le_mul_of_nonneg_left s2 hf
    have r : (1 - f) * ∑ d ∈ Finset.range (n + 1), c d
        = ∑ d ∈ Finset.range (n + 1), c d - f * ∑ d ∈ Finset.range (n + 1), c d := by ring
    rw [r]; linarith

/-- With today's `f• = 4×10⁻⁴`: the top interior holds at least 99.96% of its tree's content. -/
theorem top_holds_most_today (c : ℕ → ℝ) (hc : ∀ d, 0 ≤ c d) (h : ∀ d, c (d + 1) ≤ 4e-4 * c d) (n : ℕ) :
    0.9996 * ∑ d ∈ Finset.range n, c d ≤ c 0 := by
  have := top_holds_most (by norm_num) c hc h n
  norm_num at this ⊢
  linarith

/-! ## 24. Robert's two times (2026-12-13), wording fixed in report §25: a horizon's lifetime on our clock against τ_ℓ -/

/-- A horizon's creation-to-decay time on a clock outside the hole (ours, t₁), Corollary 5's `5120π G² M³/(ħc⁴)`, for a
mass in kg. It is not the proper time of an observer inside the hole. -/
noncomputable def lifeKg (m : ℝ) : ℝ := 5120 * π * G ^ 2 * m ^ 3 / (hbar * c ^ 4)

/-- A horizon's lifetime on our clock equals the floor `τ_ℓ = ℓ_min/c` of Postulate 1′ between 12.7 and 12.9 kg. This is a
comparison of two times only. Postulate 1′ is a lower bound on the spread of `T̂₂`; it does not say a history fits within
`τ_ℓ`, so the mass is not claimed as a point where the bulk's and our pictures part (report §25). -/
theorem lifetime_equals_tau_near_13_kg : lifeKg 12.7 < lmin / c ∧ lmin / c < lifeKg 12.9 := by
  obtain ⟨h1, h2⟩ := Planck.tau_floor
  have hd : (0 : ℝ) < hbar * c ^ 4 := by unfold hbar c; norm_num
  unfold lifeKg
  constructor
  · rw [div_lt_iff₀ hd]; unfold G hbar c at *; nlinarith [pi_lt_d6]
  · rw [lt_div_iff₀ hd]; unfold G hbar c at *; nlinarith [pi_gt_d6]

/-! ## 28. Robert's ledger (2026-12-13): closed within each projection, one budget at the bulk (Bulk_v4 Prop. 15) -/

/-- If `N` accounts are disjoint parts of one budget `E` (their sum is at most `E`) and each holds at least `m`, then
`N · m ≤ E`. -/
theorem disjoint_accounts_bound {ι : Type*} (s : Finset ι) (c : ι → ℝ) {m E : ℝ}
    (hm : ∀ i ∈ s, m ≤ c i) (hE : ∑ i ∈ s, c i ≤ E) : (s.card : ℝ) * m ≤ E := by
  have h := Finset.card_nsmul_le_sum s c m hm
  rw [nsmul_eq_mul] at h
  linarith

/-- Three or more accounts each the size of a whole side `M` cannot be disjoint parts of the two-sided budget `2M`
(12(8)): their sum exceeds it. Full-size daughters are consistent with 12(8) only if their accounts overlap. -/
theorem full_size_accounts_overlap {ι : Type*} (s : Finset ι) (c : ι → ℝ) {M : ℝ} (hM : 0 < M)
    (hs : 3 ≤ s.card) (hm : ∀ i ∈ s, M ≤ c i) : 2 * M < ∑ i ∈ s, c i := by
  by_contra h
  rw [not_lt] at h
  have hb := disjoint_accounts_bound s c hm h
  have h3 : (3 : ℝ) ≤ s.card := by exact_mod_cast hs
  nlinarith

end BulkVerify.Constructs
