import Mathlib

/-!
# Sections V–VI: complex pairing, the projection, and the dyad weights

* Eq. (11) / Postulate 3: a real complex structure `J² = -I` exists on `ℝ²ᴺ` for every `N`,
  and on `ℝⁿ` only when `n` is even — the even-dimensionality the postulate asks for.
* Proposition 5, Eq. (12): with complete pairing the friction scalar is 0.
* Corollary 3, Eq. (12′): `Λ_odd ≥ m · min |λᵢ|²`, and `Λ_odd = 0` iff no mode is unpaired
  (for non-vanishing eigenvalues).
* Requirement (ii) under Eq. (14b): a norm-nonincreasing `Σ` followed by a unitary `O` never
  raises the projected mass above 1.
* Eq. (16): the outcome probabilities on the normalized projected state sum to 1.
* Eqs. (17)/(28): thermal weights are positive, sum to 1, and their ratios are Boltzmann
  factors; for `β > 0` the lower sector is the more probable.
-/

namespace BulkVerify.Structure

open Real Matrix
open scoped Kronecker

/-- The 2×2 rotation by a right angle. -/
def J₀ : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]

theorem J₀_sq : J₀ * J₀ = -1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [J₀, Matrix.mul_apply, Fin.sum_univ_two]

/-- Eq. (11): `J = J₀ ⊗ I_N` is a complex structure on `ℝ²ᴺ`, for every `N`. -/
theorem complex_structure_exists (N : ℕ) :
    (J₀ ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)) * (J₀ ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)) = -1 := by
  rw [← Matrix.mul_kronecker_mul, J₀_sq, Matrix.mul_one]
  ext ⟨a, b⟩ ⟨a', b'⟩
  by_cases ha : a = a' <;> by_cases hb : b = b' <;>
    simp [ha, hb]

/-- Postulate 3's even-dimensionality: a real `n × n` matrix with `J² = -I` forces `n` even,
because `det(J)² = det(-I) = (-1)ⁿ` cannot be negative. -/
theorem even_of_complex_structure {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ) (h : J * J = -1) :
    Even n := by
  have hdet := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_neg, Matrix.det_one, Fintype.card_fin, mul_one] at hdet
  rcases Nat.even_or_odd n with he | ho
  · exact he
  · rw [ho.neg_one_pow] at hdet; nlinarith [mul_self_nonneg J.det]

/-- The topological friction scalar of Eq. (12) over the unpaired index set `s`. -/
noncomputable def friction {ι : Type*} (s : Finset ι) (lam : ι → ℂ) : ℝ := ∑ i ∈ s, ‖lam i‖ ^ 2

/-- Proposition 5: with complete pairing nothing is unpaired and `Λ_odd = 0`. -/
theorem friction_complete {ι : Type*} (lam : ι → ℂ) : friction ∅ lam = 0 := by
  simp [friction]

/-- Eq. (12′): `Λ_odd ≥ m · μ` for any lower bound `μ` of the `|λᵢ|²` (e.g. their minimum). -/
theorem friction_ge {ι : Type*} (s : Finset ι) (lam : ι → ℂ) (μ : ℝ)
    (h : ∀ i ∈ s, μ ≤ ‖lam i‖ ^ 2) : (s.card : ℝ) * μ ≤ friction s lam := by
  have := Finset.card_nsmul_le_sum s (fun i => ‖lam i‖ ^ 2) μ h
  rwa [nsmul_eq_mul] at this

/-- Corollary 3: for non-vanishing eigenvalues, `Λ_odd = 0` iff the pairing is complete. -/
theorem friction_eq_zero_iff {ι : Type*} (s : Finset ι) (lam : ι → ℂ)
    (h : ∀ i ∈ s, lam i ≠ 0) : friction s lam = 0 ↔ s = ∅ := by
  unfold friction
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)]
  constructor
  · intro h0
    by_contra hne
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    have := h0 i hi
    simp [h i hi] at this
  · rintro rfl; simp

/-- Requirement (ii) and Prop. 11(4): for a mixture `Σₖ pₖ |ψₖ⟩⟨ψₖ|` of unit vectors,
`Tr(Π ρ Π†) = Σₖ pₖ ‖O Σ ψₖ‖² ≤ 1` when `Σ` is norm-nonincreasing and `O` is an isometry. -/
theorem projected_mass_le_one {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] (S : V →ₗ[ℂ] W) (O : W →ₗᵢ[ℂ] W)
    (hS : ∀ v, ‖S v‖ ≤ ‖v‖) {ι : Type*} (s : Finset ι) (p : ι → ℝ) (ψ : ι → V)
    (hp : ∀ k ∈ s, 0 ≤ p k) (hsum : ∑ k ∈ s, p k = 1) (hψ : ∀ k ∈ s, ‖ψ k‖ = 1) :
    ∑ k ∈ s, p k * ‖O (S (ψ k))‖ ^ 2 ≤ 1 := by
  calc ∑ k ∈ s, p k * ‖O (S (ψ k))‖ ^ 2 ≤ ∑ k ∈ s, p k * 1 := by
        apply Finset.sum_le_sum
        intro k hk
        rw [O.norm_map]
        have h1 := hS (ψ k); rw [hψ k hk] at h1
        have h0 : 0 ≤ ‖S (ψ k)‖ := norm_nonneg _
        have : ‖S (ψ k)‖ ^ 2 ≤ 1 := by nlinarith
        exact mul_le_mul_of_nonneg_left this (hp k hk)
    _ = 1 := by simpa using hsum

/-- Eq. (16): with `ρ_eff = A / Tr A` and `Σᵢ Mᵢ = I`, the probabilities sum to 1. -/
theorem born_sum_one {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι]
    (A : Matrix n n ℂ) (hA : A.trace ≠ 0) (M : ι → Matrix n n ℂ) (hM : ∑ i, M i = 1) :
    ∑ i, (((A.trace)⁻¹ • A) * M i).trace = 1 := by
  rw [← Matrix.trace_sum, ← Finset.mul_sum, hM, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul,
    inv_mul_cancel₀ hA]

/-- The partition function of Eq. (17). -/
noncomputable def Z {ι : Type*} [Fintype ι] (β : ℝ) (E : ι → ℝ) : ℝ := ∑ m, exp (-β * E m)

/-- The thermal weights `pₙ = e^{-βEₙ}/Z` of Eqs. (17) and (28). -/
noncomputable def thermal {ι : Type*} [Fintype ι] (β : ℝ) (E : ι → ℝ) (n : ι) : ℝ :=
  exp (-β * E n) / Z β E

theorem Z_pos {ι : Type*} [Fintype ι] [Nonempty ι] (β : ℝ) (E : ι → ℝ) : 0 < Z β E :=
  Finset.sum_pos (fun _ _ => exp_pos _) Finset.univ_nonempty

theorem thermal_pos {ι : Type*} [Fintype ι] [Nonempty ι] (β : ℝ) (E : ι → ℝ) (n : ι) :
    0 < thermal β E n := div_pos (exp_pos _) (Z_pos β E)

theorem thermal_sum_one {ι : Type*} [Fintype ι] [Nonempty ι] (β : ℝ) (E : ι → ℝ) :
    ∑ n, thermal β E n = 1 := by
  unfold thermal; rw [← Finset.sum_div]; exact div_self (Z_pos β E).ne'

/-- Eq. (28): `P(n)/P(m) = e^{-β(Eₙ - Eₘ)}`. -/
theorem thermal_ratio {ι : Type*} [Fintype ι] [Nonempty ι] (β : ℝ) (E : ι → ℝ) (n m : ι) :
    thermal β E n / thermal β E m = exp (-β * (E n - E m)) := by
  unfold thermal
  rw [div_div_div_cancel_right₀ (Z_pos β E).ne', ← exp_sub]; ring_nf

/-- At positive temperature the lower-energy sector carries the larger weight. -/
theorem thermal_lower_more_probable {ι : Type*} [Fintype ι] [Nonempty ι] {β : ℝ} (hβ : 0 < β)
    (E : ι → ℝ) {n m : ι} (h : E n < E m) : thermal β E m < thermal β E n := by
  unfold thermal
  apply div_lt_div_of_pos_right _ (Z_pos β E)
  apply exp_lt_exp.mpr; nlinarith

end BulkVerify.Structure
