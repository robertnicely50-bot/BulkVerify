import Mathlib
import Lax626542Proofs.Transit

/-!
# Sections X–XIII: the dyad, entanglement, co-located worlds, projections

The dyad (26), with arbitrary branch phases `φₙ` (Prop. 9(1)):
`Ψ = Σₙ √pₙ e^{iφₙ} |n⟩_L |n⟩_R`, stored as its coefficient array `Ψ(i, j)`.

* Prop. 7(1), 9(1): `ρ_L = diag(pₙ)` for every choice of phases — each side is the tracking
  state, and one-sided statistics cannot see the phases. Local evolution only moves phases,
  so it leaves `ρ_L`, the Schmidt weights and the entropy fixed (Prop. 8(2)).
* Eq. (27): `(Ĥ_L - Ĥ_R)Ψ = 0`; `⟨Ĥ_L⟩ = ⟨Ĥ_R⟩`, `E_tot = 2E_L` (Prop. 12(2)).
* Prop. 7(4): the envariance argument, and the swap symmetry holding exactly at `p₀ = p₁`.
* Eq. (30): `⟨Ψ|U_L(t)|Ψ⟩ = Σ pₙ e^{-iEₙt/ħ}`; thermal form `Z(β+it/ħ)/Z(β)`.
* Corollary 4, Eq. (29): `R(t) = 1 - 4p₀p₁ sin²((E₁-E₀)t/2ħ)`; `R = 0` iff `p₀ = p₁ = 1/2`
  and the sine is `±1`; first zero at `πħ/|E₁-E₀|` = Eq. (7′); reset at twice that
  (Prop. 13(3)); the cycle exists iff `p₀p₁(E₁-E₀)² > 0` (Prop. 13(4)).
* Prop. 8(1): local unitaries keep product states product; the `σ_z⊗σ_z` example reaches a
  maximally mixed one-sided state (one bit) at `λt/ħ = π/4`. Prop. 8(3): no signalling.
* Prop. 10: `12 - 4 = 8` lost dimensions (rank–nullity) and `P_W P_U = P_W` for `W ⊆ U`.
-/

namespace Lax626542Proofs.Dyad

open Real Complex Matrix
open scoped Kronecker ComplexConjugate

variable {N : ℕ}

/-- The dyad (26) with branch phases `φ`. -/
noncomputable def dyad (p φ : Fin N → ℝ) : Fin N × Fin N → ℂ := fun ij =>
  if ij.1 = ij.2 then ((√(p ij.1) : ℝ) : ℂ) * exp ((φ ij.1 : ℂ) * I) else 0

/-- One side's reduced state `ρ_L(i, i') = Σⱼ Ψ(i, j) Ψ(i', j)*`. -/
def rhoL (ψ : Fin N × Fin N → ℂ) (i i' : Fin N) : ℂ := ∑ j, ψ (i, j) * conj (ψ (i', j))

theorem branch_normSq {p : ℝ} (hp : 0 ≤ p) (φ : ℝ) :
    ((√p : ℝ) : ℂ) * exp ((φ : ℂ) * I) * conj (((√p : ℝ) : ℂ) * exp ((φ : ℂ) * I)) = p := by
  rw [mul_conj, Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_eq_norm_sq,
    norm_exp_ofReal_mul_I, Real.mul_self_sqrt hp]
  simp

/-- Prop. 7(1) and Prop. 9(1): `ρ_L = diag(p)`, whatever the phases. -/
theorem rhoL_dyad (p φ : Fin N → ℝ) (hp : ∀ i, 0 ≤ p i) (i i' : Fin N) :
    rhoL (dyad p φ) i i' = if i = i' then (p i : ℂ) else 0 := by
  unfold rhoL dyad
  rw [Finset.sum_eq_single i]
  · by_cases h : i = i'
    · subst h; simp only [ite_true]; exact branch_normSq (hp i) (φ i)
    · simp [h, Ne.symm h]
  · intro j _ hj; simp [Ne.symm hj]
  · simp

/-- Prop. 7(3): a sector measurement on one side returns `n` with probability `pₙ`. -/
theorem outcome_prob (p φ : Fin N → ℝ) (hp : ∀ i, 0 ≤ p i) (n : Fin N) :
    rhoL (dyad p φ) n n = p n := by
  rw [rhoL_dyad p φ hp]; simp

/-- Eq. (27): `(Ĥ_L - Ĥ_R) Ψ = 0`, component by component. -/
theorem HL_sub_HR (p φ E : Fin N → ℝ) (ij : Fin N × Fin N) :
    ((E ij.1 - E ij.2 : ℝ) : ℂ) * dyad p φ ij = 0 := by
  unfold dyad; split_ifs with h
  · rw [h, sub_self]; simp
  · simp

/-- `|Ψ(i, j)|²` of the dyad. -/
theorem dyad_normSq (p φ : Fin N → ℝ) (hp : ∀ i, 0 ≤ p i) (i j : Fin N) :
    Complex.normSq (dyad p φ (i, j)) = if i = j then p i else 0 := by
  unfold dyad; split_ifs with h
  · rw [Complex.normSq_mul, Complex.normSq_ofReal, Real.mul_self_sqrt (hp i),
      Complex.normSq_eq_norm_sq, norm_exp_ofReal_mul_I]; simp
  · simp

/-- Eq. (27): the two sides have the same mean energy, `Σₙ pₙ Eₙ`. -/
theorem mean_L_eq_mean_R (p φ E : Fin N → ℝ) (hp : ∀ i, 0 ≤ p i) :
    ∑ ij : Fin N × Fin N, Complex.normSq (dyad p φ ij) * E ij.1 =
      ∑ ij : Fin N × Fin N, Complex.normSq (dyad p φ ij) * E ij.2 := by
  apply Finset.sum_congr rfl
  rintro ⟨i, j⟩ _
  rw [dyad_normSq p φ hp]; split_ifs with h
  · rw [h]
  · simp

/-- Prop. 12(2): `E_tot = ⟨Ĥ_L + Ĥ_R⟩ = 2 E_L`. -/
theorem total_is_twice_one_side (p φ E : Fin N → ℝ) (hp : ∀ i, 0 ≤ p i) :
    ∑ ij : Fin N × Fin N, Complex.normSq (dyad p φ ij) * (E ij.1 + E ij.2) =
      2 * ∑ ij : Fin N × Fin N, Complex.normSq (dyad p φ ij) * E ij.1 := by
  have h := mean_L_eq_mean_R p φ E hp
  simp only [mul_add, Finset.sum_add_distrib]; rw [← h]; ring

/-- Prop. 7(4), the envariance argument: if `L`'s statistics are unchanged by any operation on
`R`, a swap on `L` exchanges its labels, and `X_L X_R` restores the state, then `P(0) = P(1)`. -/
theorem envariance {S : Type*} (P : S → Fin 2 → ℝ) (XL XR : S → S) (ψ : S)
    (hR : ∀ s, P (XR s) = P s) (hL : ∀ s k, P (XL s) k = P s (Fin.rev k))
    (hfix : XL (XR ψ) = ψ) : P ψ 0 = P ψ 1 := by
  calc P ψ 0 = P (XL (XR ψ)) 0 := by rw [hfix]
    _ = P (XR ψ) 1 := hL _ 0
    _ = P ψ 1 := by rw [hR]

/-- Prop. 7(4): the two-sided swap restores the two-level dyad exactly when `p₀ = p₁`. -/
theorem swap_restores_iff (p : Fin 2 → ℝ) (hp : ∀ i, 0 ≤ p i) :
    (∀ i j, dyad p 0 (Fin.rev i, Fin.rev j) = dyad p 0 (i, j)) ↔ p 0 = p 1 := by
  constructor
  · intro h
    have h00 := h 0 0
    simp only [dyad, ite_true, Pi.zero_apply, Complex.ofReal_zero, zero_mul,
      Complex.exp_zero, mul_one] at h00
    have : √(p 1) = √(p 0) := by exact_mod_cast h00
    have := congrArg (· ^ 2) this
    simp only [Real.sq_sqrt (hp 0), Real.sq_sqrt (hp 1)] at this
    exact this.symm
  · intro h i j
    fin_cases i <;> fin_cases j <;> simp [dyad, h]

/-- Prop. 7(4): off the split, at `(0.7, 0.3)`, the swap does not restore the state. -/
theorem swap_fails_off_split : ¬ ∀ i j, dyad ![0.7, 0.3] 0 (Fin.rev i, Fin.rev j) =
    dyad ![0.7, 0.3] 0 (i, j) := by
  rw [swap_restores_iff _ (by intro i; fin_cases i <;> norm_num)]; norm_num

/-- Eq. (30): evolving one side multiplies `Ψ(i, j)` by `e^{-iEᵢt/ħ}`, and the overlap is
`Σₙ pₙ e^{-iEₙt/ħ}`. -/
theorem overlap (p φ E : Fin N → ℝ) (hp : ∀ i, 0 ≤ p i) (t ħ : ℝ) :
    ∑ ij : Fin N × Fin N, conj (dyad p φ ij) * (exp (-((E ij.1 * t / ħ : ℝ) : ℂ) * I) * dyad p φ ij) =
      ∑ n, (p n : ℂ) * exp (-((E n * t / ħ : ℝ) : ℂ) * I) := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i]
  · have h := branch_normSq (hp i) (φ i)
    simp only [dyad, ite_true]
    rw [mul_comm] at h
    linear_combination (exp (-((E i * t / ħ : ℝ) : ℂ) * I)) * h
  · intro j _ hj; simp [dyad, Ne.symm hj]
  · simp

/-- Prop. 9(2): in the thermofield double the overlap is `Z(β + it/ħ)/Z(β)`. -/
theorem overlap_thermal (β t ħ : ℝ) (E : Fin N → ℝ) :
    ∑ n, ((Real.exp (-β * E n) / ∑ m, Real.exp (-β * E m) : ℝ) : ℂ) *
        Complex.exp (-((E n * t / ħ : ℝ) : ℂ) * I) =
      (∑ n, Complex.exp (-((β : ℂ) + (t / ħ : ℝ) * I) * E n)) /
        ((∑ m, Real.exp (-β * E m) : ℝ) : ℂ) := by
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro n _
  push_cast
  rw [div_mul_eq_mul_div, ← Complex.exp_add]
  congr 2; ring

/-- Eq. (29): the two-level return probability. -/
theorem return_prob (p₀ p₁ a b : ℝ) (h : p₀ + p₁ = 1) :
    Complex.normSq ((p₀ : ℂ) * exp (-(a : ℂ) * I) + (p₁ : ℂ) * exp (-(b : ℂ) * I)) =
      1 - 4 * p₀ * p₁ * Real.sin ((b - a) / 2) ^ 2 := by
  have e1 : ∀ x : ℝ, exp (-(x : ℂ) * I) = ((Real.cos x : ℝ) : ℂ) - ((Real.sin x : ℝ) : ℂ) * I := by
    intro x
    rw [show -(x : ℂ) * I = ((-x : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I]
    push_cast; rw [Complex.cos_neg, Complex.sin_neg]; ring
  rw [e1, e1, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.sub_re,
    Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  have hs : Real.sin ((b - a) / 2) ^ 2 = 1 / 2 - Real.cos (b - a) / 2 := by
    have := Real.cos_sq ((b - a) / 2)
    rw [show 2 * ((b - a) / 2) = b - a by ring] at this
    have := Real.sin_sq_add_cos_sq ((b - a) / 2)
    linarith
  rw [hs, Real.cos_sub]
  have ha := Real.sin_sq_add_cos_sq a
  have hb := Real.sin_sq_add_cos_sq b
  obtain rfl : p₁ = 1 - p₀ := by linarith
  linear_combination p₀ ^ 2 * ha + (1 - p₀) ^ 2 * hb

/-- `R(t)` of Eq. (29) as a function of time. -/
noncomputable def R (p₀ p₁ E₀ E₁ ħ t : ℝ) : ℝ := 1 - 4 * p₀ * p₁ * Real.sin ((E₁ - E₀) * t / (2 * ħ)) ^ 2

/-- Corollary 4: `R = 0` exactly when `4p₀p₁ = 1` (the 50/50 split) and `sin² = 1`. -/
theorem R_eq_zero_iff {p₀ p₁ : ℝ} (h : p₀ + p₁ = 1) (h0 : 0 ≤ p₀) (h1 : 0 ≤ p₁) (E₀ E₁ ħ t : ℝ) :
    R p₀ p₁ E₀ E₁ ħ t = 0 ↔ p₀ = 1 / 2 ∧ Real.sin ((E₁ - E₀) * t / (2 * ħ)) ^ 2 = 1 := by
  unfold R
  have hw := Transit.weight_product_le p₀ p₁ h
  set s := Real.sin ((E₁ - E₀) * t / (2 * ħ)) ^ 2
  have hs0 : 0 ≤ s := sq_nonneg _
  have hs1 : s ≤ 1 := by simpa [s] using Real.sin_sq_le_one ((E₁ - E₀) * t / (2 * ħ))
  have hpp : 0 ≤ p₀ * p₁ := mul_nonneg h0 h1
  constructor
  · intro hR
    have hprod : 4 * (p₀ * p₁) * s = 1 := by linarith
    have hq : p₀ * p₁ = 1 / 4 := by nlinarith
    exact ⟨(Transit.weight_product_eq_iff p₀ p₁ h).mp hq, by nlinarith⟩
  · rintro ⟨rfl, hs⟩
    obtain rfl : p₁ = 1 / 2 := by linarith
    rw [hs]; norm_num

/-- Corollary 4 / Eq. (7′): at the split, the first orthogonal configuration is reached at
`t = πħ/|E₁ - E₀|`, and `R > 0` before it. -/
theorem first_zero {ħ E₀ E₁ : ℝ} (hħ : 0 < ħ) (hE : E₁ ≠ E₀) :
    R (1 / 2) (1 / 2) E₀ E₁ ħ (π * ħ / |E₁ - E₀|) = 0 ∧
      ∀ t, 0 ≤ t → t < π * ħ / |E₁ - E₀| → 0 < R (1 / 2) (1 / 2) E₀ E₁ ħ t := by
  have hd : 0 < |E₁ - E₀| := abs_pos.mpr (sub_ne_zero.mpr hE)
  constructor
  · unfold R
    rcases lt_or_gt_of_ne hE with hl | hl
    · have : (E₁ - E₀) * (π * ħ / |E₁ - E₀|) / (2 * ħ) = -(π / 2) := by
        rw [abs_of_neg (sub_neg.mpr hl)]; field_simp
      rw [this, Real.sin_neg, Real.sin_pi_div_two]; norm_num
    · have : (E₁ - E₀) * (π * ħ / |E₁ - E₀|) / (2 * ħ) = π / 2 := by
        rw [abs_of_pos (sub_pos.mpr hl)]; field_simp
      rw [this, Real.sin_pi_div_two]; norm_num
  · intro t ht0 ht
    unfold R
    set x := (E₁ - E₀) * t / (2 * ħ)
    have hx : |x| < π / 2 := by
      simp only [x, abs_div, abs_mul, abs_of_nonneg ht0, abs_of_pos (show 0 < 2 * ħ by positivity)]
      rw [div_lt_iff₀ (by positivity)]
      rw [lt_div_iff₀ hd] at ht
      nlinarith
    have hc : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩
    have := Real.sin_sq_add_cos_sq x
    nlinarith [sq_pos_of_pos hc]

/-- Prop. 13(3): the reset — `R` returns to 1 at `2πħ/|E₁ - E₀|`. -/
theorem reset {ħ E₀ E₁ : ℝ} (hħ : 0 < ħ) (hE : E₁ ≠ E₀) (p₀ p₁ : ℝ) :
    R p₀ p₁ E₀ E₁ ħ (2 * π * ħ / |E₁ - E₀|) = 1 := by
  unfold R
  have hd : 0 < |E₁ - E₀| := abs_pos.mpr (sub_ne_zero.mpr hE)
  rcases lt_or_gt_of_ne hE with hl | hl
  · have : (E₁ - E₀) * (2 * π * ħ / |E₁ - E₀|) / (2 * ħ) = -π := by
      rw [abs_of_neg (sub_neg.mpr hl)]; field_simp
    rw [this, Real.sin_neg, Real.sin_pi]; norm_num
  · have : (E₁ - E₀) * (2 * π * ħ / |E₁ - E₀|) / (2 * ħ) = π := by
      rw [abs_of_pos (sub_pos.mpr hl)]; field_simp
    rw [this, Real.sin_pi]; norm_num

/-- Prop. 13(4): the cycle exists (`R` ever leaves 1) iff `ΔE² = p₀p₁(E₁ - E₀)² > 0`. -/
theorem cycle_iff_gap {ħ : ℝ} (hħ : 0 < ħ) (p₀ p₁ E₀ E₁ : ℝ) :
    (∀ t, R p₀ p₁ E₀ E₁ ħ t = 1) ↔ p₀ * p₁ * (E₁ - E₀) ^ 2 = 0 := by
  constructor
  · intro h
    by_cases hE : E₁ = E₀
    · simp [hE]
    · have := h (π * ħ / |E₁ - E₀|)
      have h2 := (first_zero hħ hE).1
      unfold R at this h2
      have hs : Real.sin ((E₁ - E₀) * (π * ħ / |E₁ - E₀|) / (2 * ħ)) ^ 2 = 1 := by linarith
      rw [hs] at this
      have : p₀ * p₁ = 0 := by linarith
      rw [this, zero_mul]
  · intro h t
    unfold R
    rcases mul_eq_zero.mp h with h' | h'
    · rw [show 4 * p₀ * p₁ = 4 * (p₀ * p₁) by ring, h']; simp
    · have : E₁ - E₀ = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h'
      rw [this]; simp

/-- Corollary 4: the first-zero time is the Mandelstam–Tamm bound (7) at the split, Eq. (7′). -/
theorem saturates_MT (ħ E₀ E₁ : ℝ) :
    π * ħ / |E₁ - E₀| = Transit.tauQSL ħ (1 / 2) (1 / 2) E₀ E₁ :=
  (Transit.tauQSL_half ħ E₀ E₁).symm

/-- Prop. 8(1): local unitaries map product states to product states. -/
theorem product_stays_product {m n : Type*} [Fintype m] [Fintype n]
    (UA : Matrix m m ℂ) (UB : Matrix n n ℂ) (u : Matrix m Unit ℂ) (v : Matrix n Unit ℂ) :
    (UA ⊗ₖ UB) * (u ⊗ₖ v) = (UA * u) ⊗ₖ (UB * v) :=
  (Matrix.mul_kronecker_mul UA u UB v).symm

/-- `σ_z⊗σ_z` is diagonal with eigenvalue `sᵢsⱼ` (`s = ±1`); evolving `|++⟩` for
`θ = λt/ħ` multiplies each amplitude `1/2` by `e^{-iθ sᵢsⱼ}`. -/
noncomputable def zzState (θ : ℝ) : Fin 2 × Fin 2 → ℂ := fun ij =>
  if ij.1 = ij.2 then exp (-(θ : ℂ) * I) / 2 else exp ((θ : ℂ) * I) / 2

/-- Prop. 8(1): one side's reduced state is `[[1/2, cos 2θ/2], [cos 2θ/2, 1/2]]`. -/
theorem zz_rhoL (θ : ℝ) :
    rhoL (zzState θ) 0 0 = 1 / 2 ∧ rhoL (zzState θ) 1 1 = 1 / 2 ∧
      rhoL (zzState θ) 0 1 = ((Real.cos (2 * θ) / 2 : ℝ) : ℂ) := by
  have hn : ∀ x : ℝ, exp ((x : ℂ) * I) * conj (exp ((x : ℂ) * I)) = 1 := by
    intro x; rw [mul_conj, Complex.normSq_eq_norm_sq, norm_exp_ofReal_mul_I]; simp
  have hn' : ∀ x : ℝ, exp (-(x : ℂ) * I) * conj (exp (-(x : ℂ) * I)) = 1 := by
    intro x; rw [show -(x : ℂ) * I = ((-x : ℝ) : ℂ) * I by push_cast; ring]; exact hn (-x)
  have hc : ∀ x : ℝ, conj (exp ((x : ℂ) * I)) = exp (-(x : ℂ) * I) := by
    intro x; rw [← Complex.exp_conj]; simp
  have hc' : ∀ x : ℝ, conj (exp (-(x : ℂ) * I)) = exp ((x : ℂ) * I) := by
    intro x; rw [← Complex.exp_conj]; simp
  have e1 : ∀ x : ℝ, exp (-(x : ℂ) * I) = ((Real.cos x : ℝ) : ℂ) - ((Real.sin x : ℝ) : ℂ) * I := by
    intro x
    rw [show -(x : ℂ) * I = ((-x : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I]
    push_cast; rw [Complex.cos_neg, Complex.sin_neg]; ring
  have e2 : ∀ x : ℝ, exp ((x : ℂ) * I) = ((Real.cos x : ℝ) : ℂ) + ((Real.sin x : ℝ) : ℂ) * I := by
    intro x; rw [Complex.exp_mul_I]; push_cast; ring
  have hI := Complex.I_sq
  have hsc : ((Real.sin θ : ℝ) : ℂ) ^ 2 + ((Real.cos θ : ℝ) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq θ
  set cθ : ℂ := ((Real.cos θ : ℝ) : ℂ)
  set sθ : ℂ := ((Real.sin θ : ℝ) : ℂ)
  have z : ∀ ij : Fin 2 × Fin 2, zzState θ ij =
      if ij.1 = ij.2 then (cθ - sθ * I) / 2 else (cθ + sθ * I) / 2 := by
    intro ij; unfold zzState; rw [e1, e2]
  have cj : ∀ a b : ℝ, conj ((((a : ℝ) : ℂ) + ((b : ℝ) : ℂ) * I) / 2) = ((a : ℂ) - (b : ℂ) * I) / 2 := by
    intro a b; simp [map_div₀, Complex.conj_ofReal, Complex.conj_I, map_ofNat]; try ring
  have cj' : ∀ a b : ℝ, conj ((((a : ℝ) : ℂ) - ((b : ℝ) : ℂ) * I) / 2) = ((a : ℂ) + (b : ℂ) * I) / 2 := by
    intro a b; simp [map_div₀, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  have h01 : ((0 : Fin 2) = 1) = False := by simp
  have h10 : ((1 : Fin 2) = 0) = False := by simp
  refine ⟨?_, ?_, ?_⟩
  · simp only [rhoL, z, Fin.sum_univ_two, h01, ite_true, ite_false, cθ, sθ, cj, cj']
    linear_combination (1 / 2 : ℂ) * hsc - (sθ ^ 2 / 2) * hI
  · simp only [rhoL, z, Fin.sum_univ_two, h10, ite_true, ite_false, cθ, sθ, cj, cj']
    linear_combination (1 / 2 : ℂ) * hsc - (sθ ^ 2 / 2) * hI
  · simp only [rhoL, z, Fin.sum_univ_two, h01, h10, ite_true, ite_false, cθ, sθ, cj, cj']
    rw [Real.cos_two_mul]
    simp only [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_one, Complex.ofReal_ofNat]
    linear_combination (sθ ^ 2 / 2) * hI - (1 / 2 : ℂ) * hsc

/-- Prop. 8(1): at `t = πħ/(4λ)` (`θ = π/4`) one side is maximally mixed — one full bit. -/
theorem zz_one_bit :
    rhoL (zzState (π / 4)) 0 0 = 1 / 2 ∧ rhoL (zzState (π / 4)) 1 1 = 1 / 2 ∧
      rhoL (zzState (π / 4)) 0 1 = 0 := by
  obtain ⟨h1, h2, h3⟩ := zz_rhoL (π / 4)
  refine ⟨h1, h2, ?_⟩
  rw [h3, show 2 * (π / 4) = π / 2 by ring, Real.cos_pi_div_two]; simp

theorem sum_kronecker {ι m n : Type*} [Fintype ι] (A : ι → Matrix m m ℂ) (B : Matrix n n ℂ) :
    (∑ a, A a) ⊗ₖ B = ∑ a, A a ⊗ₖ B := by
  ext ⟨i, j⟩ ⟨i', j'⟩
  simp [Matrix.sum_apply, Finset.sum_mul]

/-- Prop. 8(3), no signalling: for any measurement `{M_a}` on `L` (`Σ M_a† M_a = I`), every
statistic of `R`, `Tr(ρ (I ⊗ B))`, is unchanged; so `ρ_R` is unchanged. -/
theorem no_signalling {ι m n : Type*} [Fintype ι] [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] (ρ : Matrix (m × n) (m × n) ℂ) (M : ι → Matrix m m ℂ)
    (hM : ∑ a, (M a)ᴴ * M a = 1) (B : Matrix n n ℂ) :
    ∑ a, ((M a ⊗ₖ (1 : Matrix n n ℂ)) * ρ * (M a ⊗ₖ (1 : Matrix n n ℂ))ᴴ *
      ((1 : Matrix m m ℂ) ⊗ₖ B)).trace = (ρ * ((1 : Matrix m m ℂ) ⊗ₖ B)).trace := by
  have step : ∀ a, ((M a ⊗ₖ (1 : Matrix n n ℂ)) * ρ * (M a ⊗ₖ (1 : Matrix n n ℂ))ᴴ *
      ((1 : Matrix m m ℂ) ⊗ₖ B)).trace = (ρ * (((M a)ᴴ * M a) ⊗ₖ B)).trace := by
    intro a
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, Matrix.mul_assoc,
      Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc,
      ← Matrix.mul_assoc ((M a)ᴴ ⊗ₖ 1), ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul]
    simp only [Matrix.mul_one, Matrix.one_mul]
  simp only [step]
  rw [← Matrix.trace_sum, ← Finset.mul_sum, ← sum_kronecker, hM]

/-- Prop. 10(1): `(10 - 3) + (2 - 1) = 12 - 4 = 8` dimensions are lost. -/
theorem lost_dimensions : (10 - 3) + (2 - 1) = 8 ∧ 12 - 4 = 8 := by norm_num

/-- Prop. 10(1): a linear surjection `ℝ¹² → ℝ⁴` has an 8-dimensional kernel. -/
theorem kernel_dim (f : (Fin 12 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) (hf : Function.Surjective f) :
    Module.finrank ℝ (LinearMap.ker f) = 8 := by
  have := LinearMap.finrank_range_add_finrank_ker f
  rw [LinearMap.range_eq_top.mpr hf, finrank_top, Module.finrank_fin_fun,
    Module.finrank_fin_fun] at this
  omega

/-- Prop. 10(4): descriptions from nested orientations agree, `P_W P_U = P_W` for `W ⊆ U`. -/
theorem nested_projections {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {W U : Submodule ℂ E} [W.HasOrthogonalProjection] [U.HasOrthogonalProjection] (h : W ≤ U) :
    W.starProjection ∘L U.starProjection = W.starProjection :=
  Submodule.starProjection_comp_starProjection_of_le h

end Lax626542Proofs.Dyad
