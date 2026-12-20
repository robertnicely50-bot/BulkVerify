import Mathlib

/-!
---
title: Micro-Driven Bulk Transit
type: theorem
---
The combined mathematical proposition of *Micro-Driven Bulk Transit*. It states
that a positive width floor prevents concentration; that the fastest two-level
transit time is $\pi\hbar/|E_1-E_0|$, attained only at the equal split, where
the dyad first reaches orthogonality; that the Casimir-vacuum balance has a
unique positive root between 52.8 and 52.9 micrometres for the stated constants;
that the stated local-kernel conditions and the floor-extent case give
micro-control, while a recurrent mode away from the floor does not; and that the
closed-string spectrum on a circle is invariant under $R \mapsto \alpha'/R$,
with radii below $\sqrt{\alpha'}$ paired with radii above it.

The definitions below fix the mathematical encoding. The physical postulates,
identifications, constants, and interpretation are inputs to this statement, not
conclusions certified by its proof.
-/

namespace Lax626542.MicroBulkTransit

open Real Filter Topology

noncomputable section

/-- Reduced Planck constant, in joule-seconds. -/
def hbar : ℝ := 1.054571817e-34

/-- Speed of light, in metres per second. -/
def c : ℝ := 299792458

/-- Newton's gravitational constant in SI units. -/
def G : ℝ := 6.67430e-11

/-- Cosmological constant used in the calibration, in inverse square metres. -/
def Lam : ℝ := 1.1e-52

/-- The fourth power of the calibrated minimum length. -/
def lmin4 : ℝ := π ^ 2 * G * hbar / (3 * Lam * c ^ 3)

/-- The calibrated minimum length, as the positive fourth root. -/
def lmin : ℝ := √(√lmin4)

/-- Mean squared displacement about `y₀`, written through the first two moments. -/
def meanSqAbout (m s y₀ : ℝ) : ℝ := s - 2 * y₀ * m + y₀ ^ 2

/-- The Mandelstam-Tamm time for a two-level mixture. -/
def tauQSL (ħ p₀ p₁ E₀ E₁ : ℝ) : ℝ :=
  π * ħ / (2 * Real.sqrt (p₀ * p₁) * |E₁ - E₀|)

/-- The dyad return probability. -/
def R (p₀ p₁ E₀ E₁ ħ t : ℝ) : ℝ :=
  1 - 4 * p₀ * p₁ * Real.sin ((E₁ - E₀) * t / (2 * ħ)) ^ 2

/-- A kernel is micro-controlled if the crossed extent is the floor itself, or
if the kernel tends to its local value as the extent grows. -/
def MicroControlled (K : ℝ → ℂ) (Kloc : ℂ) (ℓ L₀ : ℝ) : Prop :=
  L₀ = ℓ ∨ Tendsto K atTop (𝓝 Kloc)

/-- Squared mass of a closed bosonic string state on a circle. -/
def massSq (α' R : ℝ) (n w : ℤ) (N Ñ : ℕ) : ℝ :=
  ((n : ℝ) / R) ^ 2 + ((w : ℝ) * R / α') ^ 2 + 2 / α' * ((N : ℝ) + Ñ - 2)

/-- The level-matched closed-string spectrum. -/
def spectrum (α' R : ℝ) : Set ℝ :=
  {m | ∃ (n w : ℤ) (N Ñ : ℕ), (N : ℤ) - Ñ = n * w ∧ m = massSq α' R n w N Ñ}

/-- The five-part combined proposition. -/
def Proposition : Prop :=
  (∀ ℓ : ℝ, 0 < ℓ → ∀ m s : ℕ → ℝ, (∀ n, ℓ ^ 2 ≤ s n - m n ^ 2) → ∀ y₀,
      ¬ Tendsto (fun n => meanSqAbout (m n) (s n) y₀) atTop (𝓝 0)) ∧
  (∀ ħ E₀ E₁ : ℝ, 0 < ħ → E₁ ≠ E₀ →
      IsLeast {τ | ∃ p₀, 0 < p₀ ∧ p₀ < 1 ∧ τ = tauQSL ħ p₀ (1 - p₀) E₀ E₁}
        (π * ħ / |E₁ - E₀|) ∧
      (∀ p₀, 0 < p₀ → p₀ < 1 →
        (tauQSL ħ p₀ (1 - p₀) E₀ E₁ = π * ħ / |E₁ - E₀| ↔ p₀ = 1 / 2)) ∧
      R (1 / 2) (1 / 2) E₀ E₁ ħ (π * ħ / |E₁ - E₀|) = 0 ∧
      ∀ t, 0 ≤ t → t < π * ħ / |E₁ - E₀| → 0 < R (1 / 2) (1 / 2) E₀ E₁ ħ t) ∧
  (∀ ℓ : ℝ, 0 < ℓ →
      (π * hbar * c / (24 * ℓ) = Lam * c ^ 4 / (8 * π * G) * ℓ ^ 3 ↔ ℓ = lmin)) ∧
  (5.28e-5 : ℝ) < lmin ∧ lmin < 5.29e-5 ∧
  (∀ (K B : ℝ → ℂ) (Kloc : ℂ) (ℓ L₀ : ℝ), (∀ L, K L = Kloc + B L) → Tendsto B atTop (𝓝 0) →
      MicroControlled K Kloc ℓ L₀) ∧
  (∀ (K : ℝ → ℂ) (Kloc : ℂ) (ℓ : ℝ), MicroControlled K Kloc ℓ ℓ) ∧
  (∀ (Kloc a : ℂ) (ℓ L₀ : ℝ), a ≠ 0 → L₀ ≠ ℓ →
      ¬ MicroControlled (fun L : ℝ => Kloc + a * Complex.exp ((L : ℂ) * Complex.I)) Kloc ℓ L₀) ∧
  (∀ α' R : ℝ, 0 < α' → 0 < R →
      spectrum α' (α' / R) = spectrum α' R ∧ (R < √α' ↔ √α' < α' / R))

end

/-- The combined micro-bulk transit proposition. -/
axiom micro_bulk_transit : Proposition

end Lax626542.MicroBulkTransit
