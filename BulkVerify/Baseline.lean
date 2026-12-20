import Mathlib
import BulkVerify.Constants
import BulkVerify.Calibration

/-!
# The Sec. VIII baseline: `H_* = 1.2e14 GeV` (Bulk_v3) against the CMB amplitude and tensor bound, and the corrected
# baseline of Bulk_v4 (2026-12-13)

The first part certifies why the v3 baseline was replaced; the second certifies the v4 numbers. It certifies the arithmetic behind
the open question about the baseline run. Inputs: Planck 2018 `A_s = 2.099e-9`, reduced Planck
mass `M̄ = 2.435e18 GeV`, BICEP/Keck 2021 `r < 0.036`, and the paper's `ε_* = 0.005`.

Standard slow-roll relations (reduced-Planck units): `P_s = H²/(8π² ε M̄²)`,
`P_t = 2H²/(π² M̄²)`, `r = P_t/P_s`.

* At `H_* = 1.2e14 GeV`, `r ≈ 0.234`, above the bound 0.036.
* The amplitude at `ε_* = 0.005` fixes `H ≈ 7.01e13 GeV`, where `r = 16ε_* = 0.08`.
* The bound allows `H < H_max ≈ 4.70e13 GeV`; at `H_max` the tilt gives `κ < 9.85e-27`.
-/

namespace BulkVerify.Baseline

open Real

noncomputable section

def As : ℝ := 2.099e-9
def Mbar : ℝ := 2.435e18
def rmax : ℝ := 0.036

/-- Tensor-to-scalar ratio at Hubble rate `H` (GeV), fixing `P_s = A_s`. -/
def r (H : ℝ) : ℝ := 2 * H ^ 2 / (π ^ 2 * Mbar ^ 2 * As)

/-- The Hubble rate the measured amplitude fixes at slow-roll parameter `ε`. -/
def HAs (ε : ℝ) : ℝ := √(8 * π ^ 2 * ε * As) * Mbar

/-- The largest Hubble rate the tensor bound allows. -/
def Hmax : ℝ := π * Mbar * √(rmax * As / 2)

end

/-- At the baseline `H_* = 1.2e14 GeV`, `r ∈ (0.234, 0.235)`. -/
theorem r_baseline : (0.234 : ℝ) < r 1.2e14 ∧ r 1.2e14 < 0.235 := by
  unfold r Mbar As
  have := pi_sq_gt; have := pi_sq_lt
  constructor
  · rw [lt_div_iff₀ (by positivity)]; nlinarith
  · rw [div_lt_iff₀ (by positivity)]; nlinarith

/-- The baseline is excluded by `r < 0.036`. -/
theorem baseline_excluded : rmax < r 1.2e14 := by
  unfold rmax; linarith [r_baseline.1]

/-- `r(H_As(ε)) = 16ε`: the amplitude and the tensor ratio fix each other. -/
theorem r_at_HAs {ε : ℝ} (hε : 0 < ε) : r (HAs ε) = 16 * ε := by
  unfold r HAs
  rw [mul_pow, Real.sq_sqrt (by unfold As; positivity)]
  have := pi_pos
  field_simp [show (Mbar : ℝ) ≠ 0 by unfold Mbar; norm_num, show (As : ℝ) ≠ 0 by unfold As; norm_num]
  ring

/-- At `ε_* = 0.005`, `r = 0.08`. -/
theorem r_at_eps : r (HAs 0.005) = 0.08 := by rw [r_at_HAs (by norm_num)]; norm_num

/-- At `ε_* = 0.005` the amplitude fixes `H ∈ (7.00e13, 7.02e13) GeV`, not `1.2e14`. -/
theorem HAs_value : (7.00e13 : ℝ) < HAs 0.005 ∧ HAs 0.005 < 7.02e13 := by
  have hpos : 0 < HAs 0.005 := by
    unfold HAs Mbar; exact mul_pos (Real.sqrt_pos.mpr (by unfold As; have := pi_pos; positivity)) (by norm_num)
  apply bounds_of_pow (n := 2) (by norm_num) hpos.le (by norm_num) (by norm_num) <;>
  · unfold HAs; rw [mul_pow, Real.sq_sqrt (by unfold As; have := pi_pos; positivity)]
    unfold As Mbar; have := pi_sq_gt; have := pi_sq_lt; nlinarith

/-- `r(H) < r_max` iff `H < H_max`, for `H ≥ 0`. -/
theorem r_lt_iff {H : ℝ} (hH : 0 ≤ H) : r H < rmax ↔ H < Hmax := by
  have hmax : 0 ≤ Hmax := by unfold Hmax Mbar; have := pi_pos; positivity
  have hsq : Hmax ^ 2 = π ^ 2 * Mbar ^ 2 * (rmax * As / 2) := by
    unfold Hmax; rw [mul_pow, mul_pow, Real.sq_sqrt (by unfold rmax As; positivity)]
  have hden : 0 < π ^ 2 * Mbar ^ 2 * As := by unfold Mbar As; have := pi_pos; positivity
  unfold r
  rw [div_lt_iff₀ hden, ← pow_lt_pow_iff_left₀ hH hmax (by norm_num : (2 : ℕ) ≠ 0), hsq]
  constructor <;> intro h <;> nlinarith

/-- `H_max ∈ (4.70e13, 4.71e13) GeV`. -/
theorem Hmax_value : (4.70e13 : ℝ) < Hmax ∧ Hmax < 4.71e13 := by
  have hmax : 0 < Hmax := by
    unfold Hmax Mbar
    exact mul_pos (by have := pi_pos; positivity) (Real.sqrt_pos.mpr (by unfold rmax As; positivity))
  apply bounds_of_pow (n := 2) (by norm_num) hmax.le (by norm_num) (by norm_num) <;>
  · unfold Hmax; rw [mul_pow, mul_pow, Real.sq_sqrt (by unfold rmax As; positivity)]
    unfold rmax As Mbar; have := pi_sq_gt; have := pi_sq_lt; nlinarith

/-- At `H_* = H_max`, the tilt bound of Sec. VIII gives `κ < 9.85e-27`. -/
theorem kappa_at_Hmax {κ : ℝ} (hκ : 0 ≤ κ)
    (h : Calibration.dns (Hmax * (κ * lmin / GeVm)) ≤ 0.0042) : κ < 9.85e-27 := by
  obtain ⟨h1, h2⟩ := lmin_bounds; obtain ⟨h3, h4⟩ := Calibration.GeVm_bounds
  obtain ⟨h5, h6⟩ := Hmax_value
  have hg : 0 < GeVm := by linarith
  have hx := Calibration.tilt_limit (by have := lmin_pos; positivity) h
  have e : Hmax * (κ * lmin / GeVm) * GeVm = Hmax * κ * lmin := by field_simp
  have hx' : Hmax * (κ * lmin / GeVm) * GeVm < 0.1238 * GeVm := mul_lt_mul_of_pos_right hx hg
  rw [e] at hx'
  have hk1 : 4.70e13 * κ ≤ Hmax * κ := mul_le_mul_of_nonneg_right h5.le hκ
  nlinarith [mul_le_mul_of_nonneg_left h1.le (show 0 ≤ 4.70e13 * κ by positivity),
    mul_le_mul_of_nonneg_right hk1 lmin_pos.le]

/-! ### Bulk_v4's corrected baseline (2026-12-13): the edge of the allowed region, `ε_* = r_max/16 = 0.00225`, `H_* = H_max` -/

/-- Under the amplitude, the tensor bound is a bound on `ε`: `r(H_As(ε)) < r_max` forces `ε < 0.00225`. -/
theorem eps_bound {ε : ℝ} (hε : 0 < ε) (h : r (HAs ε) < rmax) : ε < 0.00225 := by
  rw [r_at_HAs hε] at h; unfold rmax at h; linarith

/-- At `ε_* = 0.00225` the amplitude fixes exactly `H_max`. -/
theorem HAs_at_eps_max : HAs 0.00225 = Hmax := by
  unfold HAs Hmax
  have e : 8 * π ^ 2 * 0.00225 * As = π ^ 2 * (rmax * As / 2) := by unfold rmax; ring
  rw [e, Real.sqrt_mul (sq_nonneg π), Real.sqrt_sq pi_pos.le]; ring

/-- `α_reg(0.00225) = π²/0.324 ∈ (30.4617, 30.4621)`. -/
theorem alphaReg_v4 : (30.4617 : ℝ) < Calibration.alphaReg 0.00225 ∧ Calibration.alphaReg 0.00225 < 30.4621 := by
  unfold Calibration.alphaReg; have := pi_sq_gt; have := pi_sq_lt
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; linarith
  · rw [div_lt_iff₀ (by norm_num)]; linarith

/-- The perturbative limit at the corrected baseline: `1/√(2α_reg) ∈ (0.1281, 0.1282)`. -/
theorem perturbative_limit_v4 : (0.1281 : ℝ) < 1 / √(2 * Calibration.alphaReg 0.00225) ∧
    1 / √(2 * Calibration.alphaReg 0.00225) < 0.1282 := by
  obtain ⟨h1, h2⟩ := alphaReg_v4
  have hs : 0 < √(2 * Calibration.alphaReg 0.00225) := Real.sqrt_pos.mpr (by linarith)
  have hsq := Real.sq_sqrt (show 0 ≤ 2 * Calibration.alphaReg 0.00225 by linarith)
  constructor
  · rw [lt_div_iff₀ hs]; nlinarith
  · rw [div_lt_iff₀ hs]; nlinarith

/-- Unsuppressed at `H_max`: `H_max ℓ_min ∈ (1.25e25, 1.27e25)`. -/
theorem Hl_unsuppressed_v4 : (1.25e25 : ℝ) < Hmax * (lmin / GeVm) ∧ Hmax * (lmin / GeVm) < 1.27e25 := by
  obtain ⟨h1, h2⟩ := Calibration.lmin_GeV; obtain ⟨h5, h6⟩ := Hmax_value
  constructor <;> nlinarith

/-- The inflationary Hubble length at `H_max`: `1/H_max ∈ (4.18e-30, 4.20e-30) m`. -/
theorem hubble_length_v4 : (4.18e-30 : ℝ) < GeVm / Hmax ∧ GeVm / Hmax < 4.20e-30 := by
  obtain ⟨h3, h4⟩ := Calibration.GeVm_bounds; obtain ⟨h5, h6⟩ := Hmax_value
  have hp : 0 < Hmax := by linarith
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

/-- At `H_max` the tilt bound gives `ℓ_eff = κ ℓ_min < 5.22e-31 m`, under `3.23e4` Planck lengths. -/
theorem leff_at_Hmax {κ : ℝ} (hκ : 0 ≤ κ)
    (h : Calibration.dns (Hmax * (κ * lmin / GeVm)) ≤ 0.0042) : κ * lmin < 5.22e-31 ∧ κ * lmin / lP < 3.23e4 := by
  have hk := kappa_at_Hmax hκ h
  obtain ⟨h1, h2⟩ := lmin_bounds; obtain ⟨h3, h4⟩ := lP_bounds
  have hl : κ * lmin < 5.22e-31 := by nlinarith
  refine ⟨hl, ?_⟩
  rw [div_lt_iff₀ (by linarith)]; nlinarith

/-- Prop. 11(3) at `H_max`: at `ℓ_eff = ℓ_P` the tilt shift (25) is in `(4.0e-12, 4.1e-12)`. -/
theorem tilt_at_planck_v4 : (4.0e-12 : ℝ) < Calibration.dns (Hmax * (lP / GeVm)) ∧
    Calibration.dns (Hmax * (lP / GeVm)) < 4.1e-12 := by
  obtain ⟨h3, h4⟩ := lP_bounds; obtain ⟨h5, h6⟩ := Calibration.GeVm_bounds; obtain ⟨h7, h8⟩ := Hmax_value
  have hg : 0 < GeVm := by linarith
  have hx1 : (3.849e-6 : ℝ) < Hmax * (lP / GeVm) := by rw [mul_div_assoc', lt_div_iff₀ hg]; nlinarith
  have hx2 : Hmax * (lP / GeVm) < 3.858e-6 := by rw [mul_div_assoc', div_lt_iff₀ hg]; nlinarith
  unfold Calibration.dns
  have := pi_sq_gt; have := pi_sq_lt
  constructor <;> nlinarith [mul_pos (show (0:ℝ) < 3.849e-6 by norm_num) (show (0:ℝ) < 3.849e-6 by norm_num)]

end BulkVerify.Baseline
