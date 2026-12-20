import Mathlib

/-!
# Sections II–III: the minimal transit cell and the stationary pipeline

Manuscript statements proved here:
* Corollary 1 (no concentration): under Eq. (1), `⟨(Y - y₀)²⟩ ≥ ℓ_min²` for every `y₀`,
  so no admissible sequence of states tends to a position eigenstate.
* Proposition 2, Eq. (5): `ΔE² = p₀ p₁ (E₁ - E₀)² > 0`.
* Corollary 2: the variance is largest at the equal mixture, `(E₁ - E₀)²/4`, and only there.
* Eq. (7) and (7′): the Mandelstam–Tamm time `πħ/(2ΔE)` is at least `πħ/|E₁ - E₀|`,
  with equality exactly at `p₀ = 1/2`, and it diverges as the background becomes pure.
* Remark under Eq. (4): a pure state commuting with `Ĥ` is an energy eigenstate.

States enter through their moments; the expectation is linear, so
`⟨(Y - y₀)²⟩ = ⟨Y²⟩ - 2 y₀ ⟨Y⟩ + y₀²`.
-/

namespace Lax626542Proofs.Transit

open Real Filter Topology

/-- `⟨(Y - y₀)²⟩` written through the moments `m = ⟨Y⟩` and `s = ⟨Y²⟩`. -/
def meanSqAbout (m s y₀ : ℝ) : ℝ := s - 2 * y₀ * m + y₀ ^ 2

/-- The spread about any point is the variance plus the squared offset of the mean. -/
theorem meanSqAbout_eq (m s y₀ : ℝ) : meanSqAbout m s y₀ = (s - m ^ 2) + (m - y₀) ^ 2 := by
  unfold meanSqAbout; ring

/-- Corollary 1, pointwise: Eq. (1) bounds the spread about every point by `ℓ_min²`. -/
theorem spread_ge_floor {m s ℓ : ℝ} (h : ℓ ^ 2 ≤ s - m ^ 2) (y₀ : ℝ) :
    ℓ ^ 2 ≤ meanSqAbout m s y₀ := by
  rw [meanSqAbout_eq]; nlinarith [sq_nonneg (m - y₀)]

/-- Corollary 1 (no concentration): if every state of a sequence obeys Eq. (1) with
`ℓ_min > 0`, the spread about `y₀` cannot tend to 0, which a sequence converging to the
position eigenstate `|y₀⟩` would require. -/
theorem no_concentration {m s : ℕ → ℝ} {ℓ : ℝ} (hℓ : 0 < ℓ)
    (h : ∀ n, ℓ ^ 2 ≤ s n - m n ^ 2) (y₀ : ℝ) :
    ¬ Tendsto (fun n => meanSqAbout (m n) (s n) y₀) atTop (𝓝 0) := by
  intro ht
  have hpos : (0 : ℝ) < ℓ ^ 2 := by positivity
  have hev : ∀ᶠ n in atTop, meanSqAbout (m n) (s n) y₀ ∈ Set.Ioo (-(ℓ ^ 2)) (ℓ ^ 2) :=
    ht (Ioo_mem_nhds (by linarith) hpos)
  obtain ⟨n, hn⟩ := hev.exists
  exact absurd (spread_ge_floor (h n) y₀) (not_le.mpr hn.2)

/-- Proposition 1: the minimum-width state of Eq. (2) has nonzero second moment. -/
theorem min_width_regular {ℓ : ℝ} (hℓ : 0 < ℓ) {m s : ℝ} (hm : m = 0) (hv : s - m ^ 2 = ℓ ^ 2) :
    0 < s := by subst hm; nlinarith [sq_pos_of_pos hℓ]

/-- Eq. (5): the energy variance of the dephased two-level tracking state (4). -/
theorem variance_two_level (p₀ p₁ E₀ E₁ : ℝ) (h : p₀ + p₁ = 1) :
    (p₀ * E₀ ^ 2 + p₁ * E₁ ^ 2) - (p₀ * E₀ + p₁ * E₁) ^ 2 = p₀ * p₁ * (E₁ - E₀) ^ 2 := by
  obtain rfl : p₁ = 1 - p₀ := by linarith
  ring

/-- Proposition 2: the variance is strictly positive for a genuine mixture across a gap. -/
theorem variance_pos {p₀ p₁ E₀ E₁ : ℝ} (h0 : 0 < p₀) (h1 : 0 < p₁) (hE : E₁ ≠ E₀) :
    0 < p₀ * p₁ * (E₁ - E₀) ^ 2 := by
  have : (E₁ - E₀) ^ 2 > 0 := by positivity [sub_ne_zero.mpr hE]
  positivity

/-- `p₀ p₁ = 1/4 - (p₀ - 1/2)²` on the simplex. -/
theorem weight_product (p₀ p₁ : ℝ) (h : p₀ + p₁ = 1) : p₀ * p₁ = 1 / 4 - (p₀ - 1 / 2) ^ 2 := by
  obtain rfl : p₁ = 1 - p₀ := by linarith
  ring

/-- Corollary 2: `p₀ p₁ ≤ 1/4`, with equality exactly at the equal mixture. -/
theorem weight_product_le (p₀ p₁ : ℝ) (h : p₀ + p₁ = 1) : p₀ * p₁ ≤ 1 / 4 := by
  rw [weight_product p₀ p₁ h]; nlinarith [sq_nonneg (p₀ - 1 / 2)]

theorem weight_product_eq_iff (p₀ p₁ : ℝ) (h : p₀ + p₁ = 1) : p₀ * p₁ = 1 / 4 ↔ p₀ = 1 / 2 := by
  rw [weight_product p₀ p₁ h]
  constructor
  · intro h'; nlinarith [sq_nonneg (p₀ - 1 / 2), pow_eq_zero_iff (n := 2) (a := p₀ - 1 / 2)]
  · rintro rfl; norm_num

/-- Corollary 2: the maximal variance is `(E₁ - E₀)²/4`. -/
theorem variance_le_max (p₀ p₁ E₀ E₁ : ℝ) (h : p₀ + p₁ = 1) :
    p₀ * p₁ * (E₁ - E₀) ^ 2 ≤ (E₁ - E₀) ^ 2 / 4 := by
  have := weight_product_le p₀ p₁ h
  nlinarith [sq_nonneg (E₁ - E₀)]

/-- The Mandelstam–Tamm time of Eq. (7) for the two-level background. -/
noncomputable def tauQSL (ħ p₀ p₁ E₀ E₁ : ℝ) : ℝ :=
  π * ħ / (2 * Real.sqrt (p₀ * p₁) * |E₁ - E₀|)

/-- Eq. (7′): at the equal mixture the bound is `πħ/|E₁ - E₀|`. -/
theorem tauQSL_half (ħ E₀ E₁ : ℝ) : tauQSL ħ (1 / 2) (1 / 2) E₀ E₁ = π * ħ / |E₁ - E₀| := by
  unfold tauQSL
  have : Real.sqrt (1 / 2 * (1 / 2)) = 1 / 2 := by
    rw [show (1 / 2 * (1 / 2) : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [this]; ring_nf

/-- Corollary 2: no mixture beats (7′) — the bound only weakens away from equal mixture. -/
theorem tauQSL_ge (ħ p₀ p₁ E₀ E₁ : ℝ) (hħ : 0 < ħ) (h : p₀ + p₁ = 1) (h0 : 0 < p₀) (h1 : 0 < p₁)
    (hE : E₁ ≠ E₀) : π * ħ / |E₁ - E₀| ≤ tauQSL ħ p₀ p₁ E₀ E₁ := by
  unfold tauQSL
  have hd : 0 < |E₁ - E₀| := abs_pos.mpr (sub_ne_zero.mpr hE)
  have hs : Real.sqrt (p₀ * p₁) ≤ 1 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; nlinarith [weight_product_le p₀ p₁ h]
  have hs0 : 0 < Real.sqrt (p₀ * p₁) := Real.sqrt_pos.mpr (by positivity)
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  nlinarith

/-- Corollary 2: equality in (7′) holds only at the equal mixture. -/
theorem tauQSL_eq_iff (ħ p₀ p₁ E₀ E₁ : ℝ) (hħ : 0 < ħ) (h : p₀ + p₁ = 1) (h0 : 0 < p₀)
    (h1 : 0 < p₁) (hE : E₁ ≠ E₀) : tauQSL ħ p₀ p₁ E₀ E₁ = π * ħ / |E₁ - E₀| ↔ p₀ = 1 / 2 := by
  constructor
  · intro heq
    unfold tauQSL at heq
    have hd : 0 < |E₁ - E₀| := abs_pos.mpr (sub_ne_zero.mpr hE)
    have hs0 : 0 < Real.sqrt (p₀ * p₁) := Real.sqrt_pos.mpr (by positivity)
    have hπħ : 0 < π * ħ := by positivity
    rw [div_eq_div_iff (by positivity) hd.ne'] at heq
    have hsq : Real.sqrt (p₀ * p₁) = 1 / 2 := by
      have : π * ħ * |E₁ - E₀| * (1 - 2 * Real.sqrt (p₀ * p₁)) = 0 := by linarith
      rcases mul_eq_zero.mp this with h' | h'
      · exact absurd h' (by positivity)
      · linarith
    have : p₀ * p₁ = 1 / 4 := by
      have := Real.sq_sqrt (show 0 ≤ p₀ * p₁ by positivity)
      rw [hsq] at this; linarith
    exact (weight_product_eq_iff p₀ p₁ h).mp this
  · rintro rfl
    obtain rfl : p₁ = 1 / 2 := by linarith
    exact tauQSL_half ħ E₀ E₁

/-- Corollary 2: a nearly pure background is nearly resourceless — the bound diverges as
`p₀ → 0⁺` (with `p₁ = 1 - p₀`). -/
theorem tauQSL_diverges (ħ E₀ E₁ : ℝ) (hħ : 0 < ħ) (hE : E₁ ≠ E₀) :
    Tendsto (fun p₀ => tauQSL ħ p₀ (1 - p₀) E₀ E₁) (𝓝[>] 0) atTop := by
  have hd : 0 < |E₁ - E₀| := abs_pos.mpr (sub_ne_zero.mpr hE)
  have hc : 0 < π * ħ / (2 * |E₁ - E₀|) := by positivity
  have hcont : ContinuousWithinAt (fun p₀ : ℝ => Real.sqrt (p₀ * (1 - p₀))) (Set.Ioi 0) 0 :=
    (by fun_prop : Continuous fun p₀ : ℝ => Real.sqrt (p₀ * (1 - p₀))).continuousWithinAt
  have h0 : Tendsto (fun p₀ : ℝ => Real.sqrt (p₀ * (1 - p₀))) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · simpa using hcont.tendsto
    · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with p hp
      exact Real.sqrt_pos.mpr (mul_pos hp.1 (by linarith [hp.2]))
  have hinv := (tendsto_inv_nhdsGT_zero.comp h0).const_mul_atTop hc
  refine hinv.congr' ?_
  filter_upwards with p
  simp only [Function.comp, tauQSL]
  field_simp

/-- Remark under Eq. (4): if a pure state `ψ ≠ 0` gives `[ψψ†, H] = 0`, then `ψ` is an
eigenvector of `H`; a pure superposition across a gap cannot be stationary. -/
theorem pure_stationary_is_eigen {n : Type*} [Fintype n] (H : Matrix n n ℂ) (ψ : n → ℂ)
    (hψ : ψ ≠ 0) (hc : H * Matrix.vecMulVec ψ (star ψ) = Matrix.vecMulVec ψ (star ψ) * H) :
    ∃ μ : ℂ, H.mulVec ψ = μ • ψ := by
  have hn : star ψ ⬝ᵥ ψ ≠ 0 := by
    open ComplexOrder in
    rw [Ne, dotProduct_star_self_eq_zero]; exact hψ
  have key := congrArg (fun M => M.mulVec ψ) hc
  simp only [← Matrix.mulVec_mulVec, Matrix.vecMulVec_mulVec] at key
  refine ⟨(star ψ ⬝ᵥ ψ)⁻¹ * (star ψ ⬝ᵥ H.mulVec ψ), ?_⟩
  ext i
  have hi := congrFun key i
  simp only [Matrix.mulVec_smul, Pi.smul_apply, op_smul_eq_mul] at hi
  rw [Pi.smul_apply, smul_eq_mul]
  field_simp
  linear_combination hi

end Lax626542Proofs.Transit
