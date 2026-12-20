import Mathlib

/-!
# Inputs: physical constants and the paper's stated parameters

SI values: CODATA 2018 (ħ, c, G, k_B, e) and the IAU parsec. The paper's own inputs are
`Λ = 1.1e-52 m⁻²` (Sec. VII), `H_* = 1.2e14 GeV`, `ε_* = 0.005` (Sec. VIII), the Planck 2018
spectral-index uncertainty `σ(n_s) = 0.0042`, and `H₀ = 67.4 km/s/Mpc` (Prop. 12(4)).

Lean certifies arithmetic from these inputs and the logic of each step; it does not certify
the inputs themselves.

Roots are written as square roots so that every numeric claim can be raised to a power and
checked as a rational inequality whose only irrational atom is a power of `π`.
-/

namespace Lax626542Proofs

open Real

noncomputable section

/-- reduced Planck constant, J s -/
def hbar : ℝ := 1.054571817e-34
/-- speed of light, m/s -/
def c : ℝ := 299792458
/-- Newton's constant, m³ kg⁻¹ s⁻² -/
def G : ℝ := 6.67430e-11
/-- Boltzmann constant, J/K -/
def kB : ℝ := 1.380649e-23
/-- elementary charge, C (so 1 eV = `eV` J) -/
def eV : ℝ := 1.602176634e-19
/-- parsec, m -/
def pc : ℝ := 3.0856775814913673e16
/-- cosmological constant used in Sec. VII, m⁻² -/
def Lam : ℝ := 1.1e-52
/-- `ħc` in GeV·m: lengths in GeV⁻¹ times this give metres. -/
def GeVm : ℝ := hbar * c / (1e9 * eV)

/-- Eq. (19): `ℓ_min⁴ = π² G ħ / (3 Λ c³)`. -/
def lmin4 : ℝ := π ^ 2 * G * hbar / (3 * Lam * c ^ 3)
/-- Eq. (19): `ℓ_min` as the positive fourth root. -/
def lmin : ℝ := √(√lmin4)
/-- Planck length `√(ħG/c³)`. -/
def lP : ℝ := √(hbar * G / c ^ 3)
/-- Planck time `√(ħG/c⁵)`. -/
def tP : ℝ := √(hbar * G / c ^ 5)
/-- Planck energy `√(ħc⁵/G)`. -/
def EP : ℝ := √(hbar * c ^ 5 / G)

end

theorem pi_sq_gt : (9.869600 : ℝ) < π ^ 2 := by nlinarith [pi_gt_d6]
theorem pi_sq_lt : π ^ 2 < (9.869607 : ℝ) := by nlinarith [pi_gt_d6, pi_lt_d6]

theorem lmin4_pos : 0 < lmin4 := by unfold lmin4 G hbar Lam c; positivity

theorem lmin_pos : 0 < lmin := by
  unfold lmin; exact Real.sqrt_pos.mpr (Real.sqrt_pos.mpr lmin4_pos)

theorem lmin_pow4 : lmin ^ 4 = lmin4 := by
  unfold lmin
  rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _),
    Real.sq_sqrt lmin4_pos.le]

theorem lP_pos : 0 < lP := by unfold lP hbar G c; positivity
theorem lP_sq : lP ^ 2 = hbar * G / c ^ 3 := by
  unfold lP; rw [Real.sq_sqrt (by unfold hbar G c; positivity)]
theorem tP_sq : tP ^ 2 = hbar * G / c ^ 5 := by
  unfold tP; rw [Real.sq_sqrt (by unfold hbar G c; positivity)]
theorem EP_sq : EP ^ 2 = hbar * c ^ 5 / G := by
  unfold EP; rw [Real.sq_sqrt (by unfold hbar G c; positivity)]
theorem tP_pos : 0 < tP := by unfold tP hbar G c; positivity
theorem EP_pos : 0 < EP := by unfold EP hbar G c; positivity

/-- Two-sided bounds on a positive number follow from bounds on its `n`-th power. -/
theorem bounds_of_pow {x a b : ℝ} {n : ℕ} (hn : n ≠ 0) (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h1 : a ^ n < x ^ n) (h2 : x ^ n < b ^ n) : a < x ∧ x < b :=
  ⟨(pow_lt_pow_iff_left₀ ha hx hn).mp h1, (pow_lt_pow_iff_left₀ hx hb hn).mp h2⟩

/-- `ℓ_min⁴` from Eq. (19) with the stated inputs: `7.81e-18 < ℓ_min⁴ < 7.82e-18` m⁴. -/
theorem lmin4_bounds : (7.81e-18 : ℝ) < lmin4 ∧ lmin4 < 7.82e-18 := by
  unfold lmin4 G hbar Lam c
  have h1 := pi_sq_gt; have h2 := pi_sq_lt
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; nlinarith
  · rw [div_lt_iff₀ (by norm_num)]; nlinarith

/-- `5.28e-5 < ℓ_min < 5.29e-5` m. -/
theorem lmin_bounds : (5.28e-5 : ℝ) < lmin ∧ lmin < 5.29e-5 := by
  obtain ⟨h1, h2⟩ := lmin4_bounds
  apply bounds_of_pow (n := 4) (by norm_num) lmin_pos.le (by norm_num) (by norm_num)
  · rw [lmin_pow4]; linarith [show ((5.28e-5 : ℝ)) ^ 4 < 7.81e-18 by norm_num]
  · rw [lmin_pow4]; linarith [show (7.82e-18 : ℝ) < (5.29e-5) ^ 4 by norm_num]

/-- `1.6162e-35 < ℓ_P < 1.6163e-35` m. -/
theorem lP_bounds : (1.6162e-35 : ℝ) < lP ∧ lP < 1.6163e-35 := by
  apply bounds_of_pow (n := 2) (by norm_num) lP_pos.le (by norm_num) (by norm_num) <;>
  · rw [lP_sq]; unfold hbar G c; norm_num

end Lax626542Proofs
