import Mathlib
import BulkVerify.Constants
import BulkVerify.Calibration

/-!
# Sections XIV–XVI: the Planck scale, time and the container, the topology

* Prop. 11(2), Eq. (31): `E_P t_P = ħ`; the Planck-gap transit `πħ/E_P = π t_P`.
* Corollary 5: `r_s(M_P) = 2ℓ_P`, `S = 4π k_B`, `k_B T = E_P/8π`, lifetime `5120π t_P`;
  `α_G(E) = (E/E_P)²`; with CODATA values `T ≈ 5.6e30 K`, lifetime `≈ 8.7e-40 s`.
* Prop. 11(3): `ℓ_P/ℓ_min ≈ 3.1e-31`, below `κ ≈ 3.7e-27`; `Δn_s ≈ 2.6e-11` at `ℓ_eff = ℓ_P`.
* Prop. 12(1): the dimensionless groups of `{t, E, ħ, G, c}` are exactly the combinations of
  `tE/ħ` and `E/E_P` (two of them).
* Prop. 12(4): `M = c³/(2GH)`, `2GM/c² = c/H`, `GM/c³ = 1/(2H)`; `M ≈ 9.2e52 kg` at
  `H₀ = 67.4 km/s/Mpc`.
* Postulate 1′, Eq. (35): `τ_ℓ = ℓ_min/c ≈ 1.8e-13 s`.
* Prop. 12(6), Eq. (36): `d ln ℓ_min / d ln ε_vac = -1/4`; (36) reproduces (19); a 1% change
  in `ε_vac` moves `ℓ_min` by 0.25%.
* Prop. 12(7): a mode `e^{ikt₂}` shifts the 4D mass² by `-k²`; tachyons from `0.023 eV`.
* Prop. 12(8): a total-conserving coupling keeps the two-sector dyad on `span{|00⟩, |11⟩}`,
  where `Ĥ_L - Ĥ_R = 0`.
* Prop. 13(1) and the tesseract: `(10, 2)`; 16 vertices, 32 edges (8 per direction),
  24 squares, 8 cubes, Euler characteristic 0.
-/

namespace BulkVerify.Planck

open Real

section symbolic

variable {ħ c G : ℝ}

/-- Planck mass `√(ħc/G)`, for symbolic constants. -/
noncomputable def mP (ħ c G : ℝ) : ℝ := √(ħ * c / G)
noncomputable def lPs (ħ c G : ℝ) : ℝ := √(ħ * G / c ^ 3)
noncomputable def tPs (ħ c G : ℝ) : ℝ := √(ħ * G / c ^ 5)
noncomputable def EPs (ħ c G : ℝ) : ℝ := √(ħ * c ^ 5 / G)

/-- Eq. (31): `E_P t_P = ħ`. -/
theorem EP_mul_tP (hħ : 0 < ħ) (hc : 0 < c) (hG : 0 < G) : EPs ħ c G * tPs ħ c G = ħ := by
  unfold EPs tPs
  rw [← Real.sqrt_mul (by positivity)]
  rw [show ħ * c ^ 5 / G * (ħ * G / c ^ 5) = ħ ^ 2 by field_simp]
  exact Real.sqrt_sq hħ.le

/-- Prop. 11(2): the Planck-gap transit `πħ/E_P` is `π t_P`. -/
theorem planck_transit (hħ : 0 < ħ) (hc : 0 < c) (hG : 0 < G) :
    π * ħ / EPs ħ c G = π * tPs ħ c G := by
  have hE : 0 < EPs ħ c G := Real.sqrt_pos.mpr (by positivity)
  rw [div_eq_iff hE.ne']
  linear_combination (-π) * EP_mul_tP hħ hc hG

/-- Equal nonnegative numbers are recognized by their squares. -/
theorem eq_of_sq {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ^ 2 = y ^ 2) : x = y :=
  (sq_eq_sq₀ hx hy).mp h

/-- Corollary 5: the Schwarzschild radius of a Planck mass is `2ℓ_P`. -/
theorem rs_planck (hħ : 0 < ħ) (hc : 0 < c) (hG : 0 < G) :
    2 * G * mP ħ c G / c ^ 2 = 2 * lPs ħ c G := by
  apply eq_of_sq (by unfold mP; positivity) (by unfold lPs; positivity)
  unfold mP lPs
  rw [div_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  field_simp

/-- Corollary 5: the horizon entropy `A/(4ℓ_P²)` with `A = 4π r_s²` is `4π` (units of `k_B`). -/
theorem entropy_planck (hħ : 0 < ħ) (hc : 0 < c) (hG : 0 < G) :
    4 * π * (2 * lPs ħ c G) ^ 2 / (4 * lPs ħ c G ^ 2) = 4 * π := by
  have : 0 < lPs ħ c G := Real.sqrt_pos.mpr (by positivity)
  field_simp; ring

/-- Corollary 5: `k_B T = ħc³/(8πG M_P) = E_P/(8π)`. -/
theorem temperature_planck (hħ : 0 < ħ) (hc : 0 < c) (hG : 0 < G) :
    ħ * c ^ 3 / (8 * π * G * mP ħ c G) = EPs ħ c G / (8 * π) := by
  have hm : 0 < mP ħ c G := Real.sqrt_pos.mpr (by positivity)
  have hE : EPs ħ c G = mP ħ c G * c ^ 2 := by
    apply eq_of_sq (by unfold EPs; positivity) (by positivity)
    unfold EPs mP
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; ring
  have hm2 : mP ħ c G ^ 2 = ħ * c / G := Real.sq_sqrt (by positivity)
  have hm2' : mP ħ c G ^ 2 * G = ħ * c := by rw [hm2]; field_simp
  have := pi_pos
  rw [hE, div_eq_div_iff (by positivity) (by positivity)]
  linear_combination (-8 * π * c ^ 2) * hm2'

/-- Corollary 5: the evaporation time `5120π G² M_P³/(ħc⁴)` is `5120π t_P`. -/
theorem lifetime_planck (hħ : 0 < ħ) (hc : 0 < c) (hG : 0 < G) :
    5120 * π * G ^ 2 * mP ħ c G ^ 3 / (ħ * c ^ 4) = 5120 * π * tPs ħ c G := by
  have hm2 : mP ħ c G ^ 2 = ħ * c / G := Real.sq_sqrt (by positivity)
  have ht : tPs ħ c G = G * mP ħ c G / c ^ 3 := by
    apply eq_of_sq (by unfold tPs; positivity) (by unfold mP; positivity)
    unfold tPs
    rw [div_pow, mul_pow, hm2, Real.sq_sqrt (by positivity)]
    field_simp
  rw [ht, show mP ħ c G ^ 3 = mP ħ c G ^ 2 * mP ħ c G by ring, hm2]
  field_simp

/-- Prop. 11 reading: `α_G(E) = GE²/(ħc⁵) = (E/E_P)²`. -/
theorem alphaG (hħ : 0 < ħ) (hc : 0 < c) (hG : 0 < G) (E : ℝ) :
    G * E ^ 2 / (ħ * c ^ 5) = (E / EPs ħ c G) ^ 2 := by
  unfold EPs
  rw [div_pow, Real.sq_sqrt (by positivity)]
  field_simp

end symbolic

/-! ### Numbers of Sec. XIV with CODATA values -/

/-- Corollary 5: `S = 4π k_B ≈ 12.6 k_B`. -/
theorem entropy_value : (12.56 : ℝ) < 4 * π ∧ 4 * π < 12.57 := by
  constructor <;> nlinarith [pi_gt_d6, pi_lt_d6]

theorem EP_bounds : (1.9560e9 : ℝ) < EP ∧ EP < 1.9562e9 := by
  apply bounds_of_pow (n := 2) (by norm_num) EP_pos.le (by norm_num) (by norm_num) <;>
  · rw [EP_sq]; unfold hbar c G; norm_num

theorem tP_bounds : (5.3912e-44 : ℝ) < tP ∧ tP < 5.3913e-44 := by
  apply bounds_of_pow (n := 2) (by norm_num) tP_pos.le (by norm_num) (by norm_num) <;>
  · rw [tP_sq]; unfold hbar c G; norm_num

/-- Corollary 5: `T = E_P/(8π k_B) ≈ 5.6e30 K`. -/
theorem temperature_value : (5.63e30 : ℝ) < EP / (8 * π * kB) ∧ EP / (8 * π * kB) < 5.64e30 := by
  obtain ⟨h1, h2⟩ := EP_bounds
  have := pi_gt_d6; have := pi_lt_d6
  have hk : (0 : ℝ) < 8 * π * kB := by unfold kB; positivity
  unfold kB at hk ⊢
  constructor
  · rw [lt_div_iff₀ hk]; nlinarith
  · rw [div_lt_iff₀ hk]; nlinarith

/-- Corollary 5: lifetime `5120π t_P ≈ 8.7e-40 s`. -/
theorem lifetime_value : (8.67e-40 : ℝ) < 5120 * π * tP ∧ 5120 * π * tP < 8.68e-40 := by
  obtain ⟨h1, h2⟩ := tP_bounds
  constructor <;> nlinarith [pi_gt_d6, pi_lt_d6, tP_pos]

/-- Prop. 11(3): the sub-Planckian threshold `ℓ_P/ℓ_min ≈ 3.1e-31`. -/
theorem subplanck_threshold : (3.05e-31 : ℝ) < lP / lmin ∧ lP / lmin < 3.07e-31 := by
  obtain ⟨h1, h2⟩ := lmin_bounds; obtain ⟨h3, h4⟩ := lP_bounds
  constructor
  · rw [lt_div_iff₀ lmin_pos]; nlinarith
  · rw [div_lt_iff₀ lmin_pos]; nlinarith

/-- Prop. 11(3): the threshold lies below the tilt bound `κ ≤ 3.7e-27`, so the tilt allows it. -/
theorem subplanck_allowed : lP / lmin < 3.7e-27 := by
  linarith [subplanck_threshold.2]

/-- Prop. 11(3): at `ℓ_eff = ℓ_P` the tilt shift (25) is `≈ 2.6e-11`. -/
theorem tilt_at_planck : (2.64e-11 : ℝ) < Calibration.dns (Calibration.Hstar * (lP / GeVm)) ∧
    Calibration.dns (Calibration.Hstar * (lP / GeVm)) < 2.66e-11 := by
  obtain ⟨h3, h4⟩ := lP_bounds; obtain ⟨h5, h6⟩ := Calibration.GeVm_bounds
  have hg : 0 < GeVm := by linarith
  have hx1 : (9.82e-6 : ℝ) < Calibration.Hstar * (lP / GeVm) := by
    unfold Calibration.Hstar; rw [mul_div_assoc', lt_div_iff₀ hg]; nlinarith
  have hx2 : Calibration.Hstar * (lP / GeVm) < 9.84e-6 := by
    unfold Calibration.Hstar; rw [mul_div_assoc', div_lt_iff₀ hg]; nlinarith
  unfold Calibration.dns
  have := pi_sq_gt; have := pi_sq_lt
  constructor <;> nlinarith [mul_pos (show (0:ℝ) < 9.82e-6 by norm_num) (show (0:ℝ) < 9.82e-6 by norm_num)]

/-! ### Section XV -/

/-- The variables `t, E, ħ, G, c` have dimensions (length, mass, time):
`t = T`, `E = M L² T⁻²`, `ħ = M L² T⁻¹`, `G = M⁻¹ L³ T⁻²`, `c = L T⁻¹`.
`t^a E^b ħ^c G^d c^e` is dimensionless iff the three exponent sums vanish. -/
def Dimensionless (a b c d e : ℚ) : Prop :=
  2 * b + 2 * c + 3 * d + e = 0 ∧ b + c - d = 0 ∧ a - 2 * b - c - 2 * d - e = 0

/-- Prop. 12(1): every dimensionless group is `(tE/ħ)^a (E/E_P)^(b-a)`, with
`tE/ħ = (1, 1, -1, 0, 0)` and `E/E_P = (0, 1, -1/2, 1/2, -5/2)`: exactly two groups,
so `t = (ħ/E) f(E/E_P)`. -/
theorem dimensionless_iff (a b c d e : ℚ) :
    Dimensionless a b c d e ↔
      (a, b, c, d, e) = (a * 1 + (b - a) * 0, a * 1 + (b - a) * 1, a * (-1) + (b - a) * (-1 / 2),
        a * 0 + (b - a) * (1 / 2), a * 0 + (b - a) * (-5 / 2)) := by
  unfold Dimensionless
  constructor
  · rintro ⟨h1, h2, h3⟩
    simp only [Prod.mk.injEq]
    refine ⟨by ring, by ring, by linarith, by linarith, by linarith⟩
  · intro h
    simp only [Prod.mk.injEq] at h
    obtain ⟨-, -, hc, hd, he⟩ := h
    refine ⟨by rw [hc, hd, he]; ring, by rw [hc, hd]; ring, by rw [hc, hd, he]; ring⟩

/-- The two groups are independent: neither is a multiple of the other. -/
theorem groups_independent (x y : ℚ) (h : x • ((1 : ℚ), (1 : ℚ), (-1 : ℚ), (0 : ℚ), (0 : ℚ)) +
    y • ((0 : ℚ), (1 : ℚ), (-1 / 2 : ℚ), (1 / 2 : ℚ), (-5 / 2 : ℚ)) = 0) : x = 0 ∧ y = 0 := by
  simp only [Prod.smul_mk, Prod.mk_add_mk, Prod.mk_eq_zero, smul_eq_mul] at h
  obtain ⟨h1, -, -, h4, -⟩ := h
  constructor <;> linarith

/-- Prop. 12(4): the flat-FLRW Hubble-sphere mass and its horizon identities. -/
theorem hubble_sphere {c G H : ℝ} (hc : 0 < c) (hG : 0 < G) (hH : 0 < H) :
    let M := 4 * π / 3 * (c / H) ^ 3 * (3 * H ^ 2 / (8 * π * G))
    M = c ^ 3 / (2 * G * H) ∧ 2 * G * M / c ^ 2 = c / H ∧ G * M / c ^ 3 = 1 / (2 * H) := by
  intro M
  have := pi_pos
  refine ⟨?_, ?_, ?_⟩ <;> simp only [M] <;> field_simp <;> ring

/-- `H₀ = 67.4 km/s/Mpc` in s⁻¹. -/
noncomputable def H0 : ℝ := 67.4e3 / (1e6 * pc)

/-- Prop. 12(4): `M = c³/(2GH₀) ≈ 9.2e52 kg`. -/
theorem hubble_mass : (9.24e52 : ℝ) < c ^ 3 / (2 * G * H0) ∧ c ^ 3 / (2 * G * H0) < 9.25e52 := by
  unfold c G H0 pc; norm_num

/-- Eq. (35): `τ_ℓ = ℓ_min/c ≈ 1.8e-13 s`. -/
theorem tau_floor : (1.76e-13 : ℝ) < lmin / c ∧ lmin / c < 1.77e-13 := by
  obtain ⟨h1, h2⟩ := lmin_bounds; unfold c
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; nlinarith
  · rw [div_lt_iff₀ (by norm_num)]; nlinarith

/-- Eq. (36): `ℓ(ε) = (K/ε)^{1/4}` with `K = πħc/24`. -/
noncomputable def ell (K ε : ℝ) : ℝ := (K / ε) ^ (((4 : ℕ) : ℝ)⁻¹)

theorem ell_pow4 {K ε : ℝ} (hK : 0 < K) (hε : 0 < ε) : ell K ε ^ 4 = K / ε :=
  Real.rpow_inv_natCast_pow (by positivity) (by norm_num)

theorem ell_pos {K ε : ℝ} (hK : 0 < K) (hε : 0 < ε) : 0 < ell K ε :=
  Real.rpow_pos_of_pos (by positivity) _

/-- Eq. (36) solves the balance: `πħc/(24ℓ) = ε ℓ³` at `ℓ = ell (πħc/24) ε`. -/
theorem ell_balances {ħ c ε : ℝ} (hħ : 0 < ħ) (hc : 0 < c) (hε : 0 < ε) :
    π * ħ * c / (24 * ell (π * ħ * c / 24) ε) = ε * ell (π * ħ * c / 24) ε ^ 3 := by
  have hK : 0 < π * ħ * c / 24 := by have := pi_pos; positivity
  have hl := ell_pos hK hε
  have h4 := ell_pow4 hK hε
  rw [div_eq_iff (by positivity)]
  have : ε * ell (π * ħ * c / 24) ε ^ 3 * (24 * ell (π * ħ * c / 24) ε) =
      24 * ε * ell (π * ħ * c / 24) ε ^ 4 := by ring
  rw [this, h4]; field_simp

/-- Prop. 12(6): with `ε_vac = Λc⁴/(8πG)`, (36) is (19). -/
theorem ell_is_eq19 : ell (π * hbar * c / 24) Calibration.epsVac ^ 4 = lmin4 := by
  have hK : 0 < π * hbar * c / 24 := by unfold hbar c; have := pi_pos; positivity
  rw [ell_pow4 hK Calibration.epsVac_pos]
  unfold Calibration.epsVac lmin4
  have := pi_pos
  field_simp [show (Lam : ℝ) ≠ 0 by unfold Lam; norm_num, show (c : ℝ) ≠ 0 by unfold c; norm_num,
    show (G : ℝ) ≠ 0 by unfold G; norm_num]
  ring

/-- Prop. 12(6), Eq. (36): `d ln ℓ / d ln ε = -1/4`. -/
theorem log_derivative {K : ℝ} (hK : 0 < K) (u : ℝ) :
    HasDerivAt (fun v => Real.log (ell K (Real.exp v))) (-1 / 4) u := by
  have hf : (fun v => Real.log (ell K (Real.exp v))) = fun v => (Real.log K - v) / 4 := by
    funext v
    unfold ell
    rw [Real.log_rpow (by positivity), Real.log_div hK.ne' (Real.exp_pos v).ne', Real.log_exp]
    push_cast; ring
  rw [hf]
  have := ((hasDerivAt_id u).const_sub (Real.log K)).div_const 4
  simpa using this

/-- Prop. 12(6): a 1% rise in `ε_vac` shortens `ℓ_min` by a factor in (0.9975, 0.9976),
i.e. by 0.25% (to two figures). -/
theorem one_percent {K ε : ℝ} (hK : 0 < K) (hε : 0 < ε) :
    (0.9975 : ℝ) < ell K (1.01 * ε) / ell K ε ∧ ell K (1.01 * ε) / ell K ε < 0.9976 := by
  have h1 := ell_pos hK (show 0 < 1.01 * ε by positivity)
  have h2 := ell_pos hK hε
  have hr : (ell K (1.01 * ε) / ell K ε) ^ 4 = 1 / 1.01 := by
    rw [div_pow, ell_pow4 hK (by positivity), ell_pow4 hK hε]; field_simp
  apply bounds_of_pow (n := 4) (by norm_num) (div_pos h1 h2).le (by norm_num) (by norm_num) <;>
  · rw [hr]; norm_num

/-- Prop. 12(7): along `t₂`, `∂²/∂t₂² e^{ikt₂} = -k² e^{ikt₂}`; in signature `(-,-,+,+,+)` the
term `-∂²_{t₂}` therefore adds `+k²`, so the 4D mass² is `m² - k²`. -/
theorem second_time_mode (k s : ℝ) :
    HasDerivAt (fun x : ℝ => (k : ℂ) * Complex.I * Complex.exp ((k : ℂ) * Complex.I * x))
      (-(k : ℂ) ^ 2 * Complex.exp ((k : ℂ) * Complex.I * s)) s := by
  have h1 : HasDerivAt (fun x : ℝ => (k : ℂ) * Complex.I * (x : ℂ)) ((k : ℂ) * Complex.I) s := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := s)).const_mul ((k : ℂ) * Complex.I))
  have h2 := (h1.cexp).const_mul ((k : ℂ) * Complex.I)
  convert h2 using 1
  rw [show ((k : ℂ) * Complex.I) * (Complex.exp ((k : ℂ) * Complex.I * s) * ((k : ℂ) * Complex.I)) =
    (k : ℂ) ^ 2 * Complex.I ^ 2 * Complex.exp ((k : ℂ) * Complex.I * s) by ring, Complex.I_sq]
  ring

/-- Prop. 12(7): the lightest compact-metric mode `n = 1`, `2πħc/ℓ_min ≈ 0.023 eV`. -/
theorem tachyon_threshold : (0.0234 : ℝ) < 2 * π * hbar * c / (lmin * eV) ∧
    2 * π * hbar * c / (lmin * eV) < 0.0235 := by
  obtain ⟨h1, h2⟩ := lmin_bounds
  have := pi_gt_d6; have := pi_lt_d6
  have hl := lmin_pos
  have hd : 0 < lmin * eV := by unfold eV; positivity
  unfold hbar c eV at *
  constructor
  · rw [lt_div_iff₀ hd]; nlinarith
  · rw [div_lt_iff₀ hd]; nlinarith

/-- Prop. 12(8), first step: a matrix commuting with a diagonal `D` has `V x y = 0`
whenever `D x ≠ D y`. -/
theorem commute_diagonal {n : Type*} [Fintype n] [DecidableEq n] (D : n → ℝ)
    (V : Matrix n n ℂ) (h : V * Matrix.diagonal (fun i => (D i : ℂ)) =
      Matrix.diagonal (fun i => (D i : ℂ)) * V) (x y : n) (hxy : D x ≠ D y) : V x y = 0 := by
  have := congrFun (congrFun h x) y
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at this
  have : V x y * ((D y : ℂ) - D x) = 0 := by linear_combination this
  rcases mul_eq_zero.mp this with h' | h'
  · exact h'
  · exact absurd (by exact_mod_cast (sub_eq_zero.mp h').symm) hxy

/-- The total energy `Eᵢ + Eⱼ` of `|ij⟩` under `Ĥ_L + Ĥ_R`. -/
def totalE (E : Fin 2 → ℝ) (ij : Fin 2 × Fin 2) : ℝ := E ij.1 + E ij.2

/-- Prop. 12(8): for `E₀ ≠ E₁`, any `V` that commutes with `Ĥ_L + Ĥ_R` (eigenvalue
`Eᵢ + Eⱼ` on `|ij⟩`) maps states on `span{|00⟩, |11⟩}` into that span, where
`Ĥ_L - Ĥ_R = 0`: the split stays exact under every total-conserving coupling. -/
theorem passive_split (E : Fin 2 → ℝ) (hE : E 0 ≠ E 1) (V : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (h : V * Matrix.diagonal (fun ij => (totalE E ij : ℂ)) =
      Matrix.diagonal (fun ij => (totalE E ij : ℂ)) * V)
    (ψ : Fin 2 × Fin 2 → ℂ) (h01 : ψ (0, 1) = 0) (h10 : ψ (1, 0) = 0) :
    V.mulVec ψ (0, 1) = 0 ∧ V.mulVec ψ (1, 0) = 0 := by
  have hv := commute_diagonal (totalE E) V h
  have n1 : totalE E (0, 1) ≠ totalE E (0, 0) := fun h' => hE (by unfold totalE at h'; linarith)
  have n2 : totalE E (0, 1) ≠ totalE E (1, 1) := fun h' => hE (by unfold totalE at h'; linarith)
  have n3 : totalE E (1, 0) ≠ totalE E (0, 0) := fun h' => hE (by unfold totalE at h'; linarith)
  have n4 : totalE E (1, 0) ≠ totalE E (1, 1) := fun h' => hE (by unfold totalE at h'; linarith)
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]
  rw [h01, h10, hv (0, 1) (0, 0) n1, hv (0, 1) (1, 1) n2, hv (1, 0) (0, 0) n3,
    hv (1, 0) (1, 1) n4]
  simp

/-! ### Section XVI -/

/-- Prop. 13(1): nine spatial + one time, plus the extra time and the bulk dimension. -/
theorem signature_count : (9 + 1, 1 + 1) = (10, 2) ∧ (9 + 1) + 1 + 1 = 12 := by decide

/-- Tesseract vertices: `{0,1}⁴`. -/
abbrev Vtx := Fin 4 → Bool

/-- A `k`-face is a lowest vertex `v` and a set `S` of `k` free directions with `v` false on `S`;
this indexes each face exactly once. -/
def faces (k : ℕ) : Finset (Vtx × Finset (Fin 4)) :=
  Finset.univ.filter fun vS => vS.2.card = k ∧ ∀ i ∈ vS.2, vS.1 i = false

theorem tesseract_counts :
    (faces 0).card = 16 ∧ (faces 1).card = 32 ∧ (faces 2).card = 24 ∧ (faces 3).card = 8 := by
  decide +kernel

/-- Edges run in four directions, eight in each. -/
theorem edges_per_direction (i : Fin 4) :
    ((faces 1).filter fun vS => vS.2 = {i}).card = 8 := by
  revert i; decide +kernel

theorem tesseract_euler : (16 : ℤ) - 32 + 24 - 8 = 0 := by norm_num

end BulkVerify.Planck
