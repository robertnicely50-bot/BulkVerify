import Mathlib
import Lax626542Proofs.Constants

/-!
# Sections VII–VIII: vacuum calibration and the perturbation signature

* Eq. (18): `ζ(-1) = -1/12` (Mathlib's Riemann zeta) and the regularized Casimir energy.
* Eq. (19): the balance `πħc/(24ℓ) = ε_vac ℓ³` holds iff `ℓ⁴ = π²Għ/(3Λc³)`; one positive root;
  `[Għ/(Λc³)] = m⁴`.
* Sec. VII remarks, with `Λ = 1.1e-52 m⁻²`: `ℓ_min ≈ 5.3e-5 m`; the dark-energy length
  `≈ 8.8e-5 m`; their ratio is exactly `(24/π)^{1/4}`, within a factor of two; about twenty
  below a millimetre; about thirty orders above the Planck length.
  **Finding:** `ℓ_min⁴ = 7.81e-18 m⁴`, printed as `≈ 7.9e-18`; to two figures it is `7.8e-18`.
* Eqs. (22)–(25): the prefactor of (24), the first-order square, the tilt shift as the
  logarithmic derivative of the correction (`ε_*` cancels), the perturbative limit `≈ 0.19`,
  the tilt limit `H_*ℓ_eff ≤ 0.1238`, and from it `κ < 3.86e-27`, `ℓ_eff < 2.04e-31 m`.
-/

namespace Lax626542Proofs.Calibration

open Real

/-- `ζ(-1) = -1/12`. -/
theorem zeta_neg_one : riemannZeta (-1) = -1 / 12 := by
  have h := riemannZeta_neg_nat_eq_bernoulli 1
  rw [Nat.cast_one] at h
  rw [h, bernoulli_two]; norm_num

/-- Eq. (18): `(ħπc/2ℓ) ζ(-1) = -πħc/(24ℓ)`. -/
theorem casimir (ħ c ℓ : ℝ) :
    ((ħ * π * c / (2 * ℓ) : ℝ) : ℂ) * riemannZeta (-1) = ((-(π * ħ * c / (24 * ℓ)) : ℝ) : ℂ) := by
  rw [zeta_neg_one]; push_cast; field_simp; ring

/-- Eq. (19): the balance holds exactly when `ℓ⁴ = π²Għ/(3Λc³)`. -/
theorem balance_iff {ħ c G Λ ℓ : ℝ} (hc : 0 < c) (hG : 0 < G) (hΛ : 0 < Λ)
    (hℓ : 0 < ℓ) :
    π * ħ * c / (24 * ℓ) = Λ * c ^ 4 / (8 * π * G) * ℓ ^ 3 ↔
      ℓ ^ 4 = π ^ 2 * G * ħ / (3 * Λ * c ^ 3) := by
  have hπ := pi_pos
  rw [div_eq_iff (by positivity), eq_div_iff (by positivity), div_mul_eq_mul_div,
    div_mul_eq_mul_div, eq_div_iff (by positivity)]
  constructor
  · intro h
    have : 8 * c * (ℓ ^ 4 * (3 * Λ * c ^ 3) - π ^ 2 * G * ħ) = 0 := by linear_combination -h
    rcases mul_eq_zero.mp this with h' | h'
    · exact absurd h' (by positivity)
    · linarith
  · intro h; linear_combination -(8 * c) * h

/-- Eq. (19) has one positive root, the `ℓ_min` of the constants module. -/
theorem lmin_unique {ℓ : ℝ} (hℓ : 0 < ℓ) : ℓ ^ 4 = lmin4 ↔ ℓ = lmin := by
  constructor
  · intro h
    rw [← lmin_pow4] at h
    exact (pow_left_inj₀ hℓ.le lmin_pos.le (by norm_num)).mp h
  · rintro rfl; exact lmin_pow4

/-- Dimensions as exponent vectors `(length, mass, time)`. -/
def dimG : Fin 3 → ℤ := ![3, -1, -2]
def dimHbar : Fin 3 → ℤ := ![2, 1, -1]
def dimLam : Fin 3 → ℤ := ![-2, 0, 0]
def dimC : Fin 3 → ℤ := ![1, 0, -1]

/-- Sec. VII, first remark: `[Għ/(Λc³)] = m⁴`. -/
theorem eq19_dimension : dimG + dimHbar - dimLam - 3 • dimC = ![4, 0, 0] := by
  ext i; fin_cases i <;> rfl

/-- **Printed-value finding.** Sec. VII prints `ℓ_min⁴ ≈ 7.9e-18 m⁴`; with `Λ = 1.1e-52` the
value is between `7.81e-18` and `7.82e-18`, so its two-figure rounding is `7.8e-18`. -/
theorem lmin4_two_figures : (7.75e-18 : ℝ) ≤ lmin4 ∧ lmin4 < 7.85e-18 := by
  obtain ⟨h1, h2⟩ := lmin4_bounds; constructor <;> linarith

/-- Sec. VII: `ℓ_min ≈ 5.3e-5 m` (two figures). -/
theorem lmin_two_figures : (5.25e-5 : ℝ) ≤ lmin ∧ lmin < 5.35e-5 := by
  obtain ⟨h1, h2⟩ := lmin_bounds; constructor <;> linarith

/-- The vacuum energy density `ε_vac = Λc⁴/(8πG)`. -/
noncomputable def epsVac : ℝ := Lam * c ^ 4 / (8 * π * G)

theorem epsVac_pos : 0 < epsVac := by unfold epsVac Lam c G; have := pi_pos; positivity

/-- Fourth power of the dark-energy length `(ħc/ε_vac)^{1/4}`. -/
noncomputable def lDE4 : ℝ := hbar * c / epsVac
noncomputable def lDE : ℝ := √(√lDE4)

theorem lDE4_eq : lDE4 = 8 * π * G * hbar / (Lam * c ^ 3) := by
  unfold lDE4 epsVac; have := pi_pos
  field_simp [show (Lam : ℝ) ≠ 0 by unfold Lam; norm_num, show (c : ℝ) ≠ 0 by unfold c; norm_num,
    show (G : ℝ) ≠ 0 by unfold G; norm_num]

theorem lDE4_pos : 0 < lDE4 := by rw [lDE4_eq]; unfold G hbar Lam c; have := pi_pos; positivity

theorem lDE_pos : 0 < lDE := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr lDE4_pos)

theorem lDE_pow4 : lDE ^ 4 = lDE4 := by
  unfold lDE
  rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _),
    Real.sq_sqrt lDE4_pos.le]

/-- Sec. VII: the dark-energy length is `≈ 8.8e-5 m`. -/
theorem lDE_bounds : (8.78e-5 : ℝ) < lDE ∧ lDE < 8.80e-5 := by
  apply bounds_of_pow (n := 4) (by norm_num) lDE_pos.le (by norm_num) (by norm_num) <;>
  · rw [lDE_pow4, lDE4_eq]; unfold G hbar Lam c
    have := pi_gt_d6; have := pi_lt_d6
    first
    | (rw [lt_div_iff₀ (by norm_num)]; nlinarith)
    | (rw [div_lt_iff₀ (by norm_num)]; nlinarith)

/-- Sec. VII: `(ℓ_DE/ℓ_min)⁴ = 24/π` exactly, independent of every constant. -/
theorem ratio_pow4 : (lDE / lmin) ^ 4 = 24 / π := by
  rw [div_pow, lDE_pow4, lmin_pow4, lDE4_eq]; unfold lmin4
  have := pi_pos
  field_simp [show (Lam : ℝ) ≠ 0 by unfold Lam; norm_num, show (c : ℝ) ≠ 0 by unfold c; norm_num,
    show (G : ℝ) ≠ 0 by unfold G; norm_num, show (hbar : ℝ) ≠ 0 by unfold hbar; norm_num]
  ring

/-- Sec. VII: "within a factor of two of the dark-energy length": the ratio is in (1.66, 1.67). -/
theorem ratio_bounds : (1.66 : ℝ) < lDE / lmin ∧ lDE / lmin < 1.67 := by
  have hpos : 0 < lDE / lmin := div_pos lDE_pos lmin_pos
  have := pi_gt_d6; have := pi_lt_d6
  apply bounds_of_pow (n := 4) (by norm_num) hpos.le (by norm_num) (by norm_num) <;>
  · rw [ratio_pow4]
    first
    | (rw [lt_div_iff₀ pi_pos]; nlinarith)
    | (rw [div_lt_iff₀ pi_pos]; nlinarith)

/-- Sec. VII: "a factor of about twenty below a millimeter". -/
theorem mm_ratio : (18.9 : ℝ) < 1e-3 / lmin ∧ 1e-3 / lmin < 19.0 := by
  obtain ⟨h1, h2⟩ := lmin_bounds
  constructor
  · rw [lt_div_iff₀ lmin_pos]; nlinarith
  · rw [div_lt_iff₀ lmin_pos]; nlinarith

/-- Sec. VII: "about thirty orders of magnitude above the Planck length". -/
theorem planck_ratio : (1e30 : ℝ) < lmin / lP ∧ lmin / lP < 1e31 := by
  obtain ⟨h1, h2⟩ := lmin_bounds; obtain ⟨h3, h4⟩ := lP_bounds
  constructor
  · rw [lt_div_iff₀ lP_pos]; nlinarith
  · rw [div_lt_iff₀ lP_pos]; nlinarith

/-! ### Section VIII -/

/-- Eq. (23): `α_reg = π²/(144 ε_*)`. -/
noncomputable def alphaReg (ε : ℝ) : ℝ := π ^ 2 / (144 * ε)

/-- Sec. VIII: at `ε_* = 0.005`, `α_reg ≈ 13.708`. -/
theorem alphaReg_bounds : (13.7077 : ℝ) < alphaReg 0.005 ∧ alphaReg 0.005 < 13.7079 := by
  unfold alphaReg; have := pi_sq_gt; have := pi_sq_lt
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; linarith
  · rw [div_lt_iff₀ (by norm_num)]; linarith

/-- Sec. VIII: `2α_reg ≈ 27.416`. -/
theorem two_alphaReg_bounds : (27.4155 : ℝ) < 2 * alphaReg 0.005 ∧ 2 * alphaReg 0.005 < 27.4158 := by
  have e : 2 * alphaReg 0.005 = π ^ 2 / 0.36 := by unfold alphaReg; ring
  rw [e]; have := pi_sq_gt; have := pi_sq_lt
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; linarith
  · rw [div_lt_iff₀ (by norm_num)]; linarith

/-- Eq. (24), the prefactor: in de Sitter (`aη = -1/H`) with `z² = 2ε a²` (reduced Planck
units), `k³/(2π²) · |R_k|²` from the mode (22) at zeroth order equals
`H²/(8π²ε) · (1 + (kη)²)`, which tends to `H²/(8π²ε)` outside the horizon. -/
theorem power_prefactor (k a η H ε : ℝ) (hk : k ≠ 0) (hη : η ≠ 0) (ha : a ≠ 0) (hε : ε ≠ 0)
    (hH : H ≠ 0) (hdS : a * η = -1 / H) :
    k ^ 3 / (2 * π ^ 2) * (1 / (2 * k * (2 * ε * a ^ 2))) * (1 + 1 / (k * η) ^ 2) =
      H ^ 2 / (8 * π ^ 2 * ε) * (1 + (k * η) ^ 2) := by
  have hπ := pi_pos
  have ha' : a = -1 / (H * η) := by
    rw [eq_div_iff (mul_ne_zero hH hη)]; field_simp at hdS; linarith
  subst ha'
  field_simp
  ring

/-- The modulus of the mode's `(1 - i/kη)` factor: `|1 - i/(kη)|² = 1 + 1/(kη)²`. -/
theorem mode_factor (k η : ℝ) :
    Complex.normSq (1 - Complex.I / ((k * η : ℝ) : ℂ)) = 1 + 1 / (k * η) ^ 2 := by
  rcases eq_or_ne (k * η) 0 with h | h
  · simp [h]
  · rw [Complex.normSq_apply]
    simp [Complex.div_re, Complex.div_im, Complex.normSq_ofReal]
    field_simp

/-- Eq. (24) at first order: squaring `[1 - α x²]` gives `1 - 2α x²` plus `O(x⁴)`. -/
theorem first_order_square (α x : ℝ) : (1 - α * x ^ 2) ^ 2 = 1 - 2 * α * x ^ 2 + α ^ 2 * x ^ 4 := by
  ring

/-- Eq. (25): with `d ln H_k / d ln k = -ε_*`, the correction `-2α ℓ² H_k²` of (24) changes
with `ln k` at the rate `4 α ε_* ℓ² H_k²`. -/
theorem tilt_derivative (Hk : ℝ → ℝ) (u ε α ℓ : ℝ) (hH : HasDerivAt Hk (-ε * Hk u) u) :
    HasDerivAt (fun v => -2 * α * ℓ ^ 2 * Hk v ^ 2) (4 * α * ε * ℓ ^ 2 * Hk u ^ 2) u := by
  have h := (hH.pow 2).const_mul (-2 * α * ℓ ^ 2)
  have hderiv : (-2 * α * ℓ ^ 2 * (((2 : ℕ) : ℝ) * Hk u ^ (2 - 1) * (-ε * Hk u))) =
      4 * α * ε * ℓ ^ 2 * Hk u ^ 2 := by ring
  rw [hderiv] at h
  exact h

/-- Eq. (25): `ε_*` cancels, `4 α_reg ε_* (Hℓ)² = (π²/36)(Hℓ)²`. -/
theorem tilt_coefficient (ε x : ℝ) (hε : ε ≠ 0) : 4 * alphaReg ε * ε * x ^ 2 = π ^ 2 / 36 * x ^ 2 := by
  unfold alphaReg; field_simp; ring

/-- Sec. VIII: the series is perturbative, `2α x² < 1`, exactly when `x < 1/√(2α)`. -/
theorem perturbative_iff {α x : ℝ} (hα : 0 < α) (hx : 0 ≤ x) :
    2 * α * x ^ 2 < 1 ↔ x < 1 / √(2 * α) := by
  have hs : 0 < √(2 * α) := Real.sqrt_pos.mpr (by positivity)
  have hsq : (x * √(2 * α)) ^ 2 = 2 * α * x ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  rw [lt_div_iff₀ hs, ← hsq, sq_lt_one_iff₀ (by positivity)]

/-- Sec. VIII: the perturbative limit `1/√(2α_reg) ≈ 0.19` at `ε_* = 0.005`. -/
theorem perturbative_limit : (0.1909 : ℝ) < 1 / √(2 * alphaReg 0.005) ∧
    1 / √(2 * alphaReg 0.005) < 0.1910 := by
  obtain ⟨h1, h2⟩ := two_alphaReg_bounds
  have hs : 0 < √(2 * alphaReg 0.005) := Real.sqrt_pos.mpr (by linarith)
  have hsq := Real.sq_sqrt (show 0 ≤ 2 * alphaReg 0.005 by linarith)
  constructor
  · rw [lt_div_iff₀ hs]; nlinarith
  · rw [div_lt_iff₀ hs]; nlinarith

/-- The tilt shift of Eq. (25). -/
noncomputable def dns (x : ℝ) : ℝ := π ^ 2 / 36 * x ^ 2

/-- Sec. VIII: `Δn_s ≤ 0.0042` forces `H_* ℓ_eff < 0.1238`, and `0.12` (as printed) satisfies it. -/
theorem tilt_limit {x : ℝ} (hx : 0 ≤ x) (h : dns x ≤ 0.0042) : x < 0.1238 := by
  unfold dns at h; have := pi_sq_gt; nlinarith

theorem tilt_limit_attained : dns 0.12 ≤ 0.0042 ∧ (0.1237 : ℝ) ^ 2 * π ^ 2 / 36 ≤ 0.0042 := by
  unfold dns; have := pi_sq_lt; constructor <;> nlinarith

/-- `H_* = 1.2e14 GeV`. -/
noncomputable def Hstar : ℝ := 1.2e14

theorem GeVm_bounds : (1.9732698e-16 : ℝ) < GeVm ∧ GeVm < 1.9732699e-16 := by
  unfold GeVm hbar c eV; norm_num

/-- Sec. VIII: `ℓ_min ≈ 2.7e11 GeV⁻¹`. -/
theorem lmin_GeV : (2.67e11 : ℝ) < lmin / GeVm ∧ lmin / GeVm < 2.69e11 := by
  obtain ⟨h1, h2⟩ := lmin_bounds; obtain ⟨h3, h4⟩ := GeVm_bounds
  have hg : 0 < GeVm := by linarith
  constructor
  · rw [lt_div_iff₀ hg]; nlinarith
  · rw [div_lt_iff₀ hg]; nlinarith

/-- Sec. VIII: unsuppressed, `H_* ℓ_min ≈ 3e25`. -/
theorem Hl_unsuppressed : (3.2e25 : ℝ) < Hstar * (lmin / GeVm) ∧ Hstar * (lmin / GeVm) < 3.23e25 := by
  obtain ⟨h1, h2⟩ := lmin_GeV; unfold Hstar; constructor <;> nlinarith

/-- Sec. VIII: the inflationary Hubble length `1/H_*` is `≈ 1.6e-30 m`, "~10⁻³⁰ m". -/
theorem hubble_length : (1.64e-30 : ℝ) < GeVm / Hstar ∧ GeVm / Hstar < 1.65e-30 := by
  obtain ⟨h3, h4⟩ := GeVm_bounds; unfold Hstar
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; nlinarith
  · rw [div_lt_iff₀ (by norm_num)]; nlinarith

/-- Sec. VIII: an unsuppressed imprint (`κ = 1`) is excluded by the tilt. -/
theorem unsuppressed_excluded : 0.0042 < dns (Hstar * (lmin / GeVm)) := by
  obtain ⟨h1, _⟩ := Hl_unsuppressed; unfold dns; have := pi_sq_gt; nlinarith

/-- Sec. VIII: the tilt bound on the suppression factor, `ℓ_eff = κ ℓ_min` (21a):
`Δn_s ≤ 0.0042` forces `κ < 3.86e-27` ("κ ≲ 4e-27"). -/
theorem kappa_bound {κ : ℝ} (hκ : 0 ≤ κ) (h : dns (Hstar * (κ * lmin / GeVm)) ≤ 0.0042) :
    κ < 3.86e-27 := by
  obtain ⟨h1, h2⟩ := lmin_bounds; obtain ⟨h3, h4⟩ := GeVm_bounds
  have hg : 0 < GeVm := by linarith
  have hx := tilt_limit (by unfold Hstar; have := lmin_pos; positivity) h
  have e : Hstar * (κ * lmin / GeVm) * GeVm = 1.2e14 * κ * lmin := by
    unfold Hstar; field_simp
  have hx' : Hstar * (κ * lmin / GeVm) * GeVm < 0.1238 * GeVm := mul_lt_mul_of_pos_right hx hg
  rw [e] at hx'
  nlinarith [mul_le_mul_of_nonneg_left h1.le hκ]

/-- Sec. VIII: the corresponding imprint length, `ℓ_eff < 2.04e-31 m` ("≲ 2e-31 m"). -/
theorem leff_bound {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (h : dns (Hstar * (ℓ / GeVm)) ≤ 0.0042) : ℓ < 2.04e-31 := by
  obtain ⟨h3, h4⟩ := GeVm_bounds
  have hg : 0 < GeVm := by linarith
  have hx := tilt_limit (by unfold Hstar; positivity) h
  have e : Hstar * (ℓ / GeVm) * GeVm = 1.2e14 * ℓ := by unfold Hstar; field_simp
  have hx' : Hstar * (ℓ / GeVm) * GeVm < 0.1238 * GeVm := mul_lt_mul_of_pos_right hx hg
  rw [e] at hx'
  nlinarith

/-- Sec. VIII with the printed `H_* ℓ_eff = 0.12`: `ℓ_eff ≈ 2e-31 m`, about `10⁴` Planck
lengths, and `κ ≈ 3.7e-27` (the value Sec. XIV quotes). -/
theorem printed_chain :
    let leff := 0.12 / Hstar * GeVm
    (1.97e-31 : ℝ) < leff ∧ leff < 1.98e-31 ∧ (1.2e4 : ℝ) < leff / lP ∧ leff / lP < 1.23e4 ∧
      (3.7e-27 : ℝ) < leff / lmin ∧ leff / lmin < 3.75e-27 := by
  intro leff
  obtain ⟨h1, h2⟩ := lmin_bounds; obtain ⟨h3, h4⟩ := GeVm_bounds; obtain ⟨h5, h6⟩ := lP_bounds
  have hl : leff = 1e-15 * GeVm := by simp only [leff, Hstar]; norm_num
  refine ⟨by rw [hl]; nlinarith, by rw [hl]; nlinarith, ?_, ?_, ?_, ?_⟩
  · rw [lt_div_iff₀ lP_pos, hl]; nlinarith
  · rw [div_lt_iff₀ lP_pos, hl]; nlinarith
  · rw [lt_div_iff₀ lmin_pos, hl]; nlinarith
  · rw [div_lt_iff₀ lmin_pos, hl]; nlinarith

end Lax626542Proofs.Calibration
