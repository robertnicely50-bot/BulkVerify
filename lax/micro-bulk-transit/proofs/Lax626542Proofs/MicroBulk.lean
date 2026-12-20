import Lax626542.MicroBulkTransit
import Lax626542Proofs.Transit
import Lax626542Proofs.Calibration
import Lax626542Proofs.Dyad

/-!
# The paper in one proposition

`MicroBulkTransit` states the content of "Micro-Driven Bulk Transit" (Bulk_v4) as one `Prop`. This
follows Mathlib's `RiemannHypothesis`: one named statement you can `#check`. Unlike RH, it is proved
here (`micro_bulk_transit`), by assembling the module theorems cited below and the two results of
this file.

The thesis: the transit fee is set by micro data (the width floor, the gap, the split) and
denominated in `ħ`, whichever bulk is the real one.

**Why the readings.** The author's position (2026-12-20): a macro bulk cannot rule out compaction,
and a micro bulk cannot rule out expanse, so the claim must hold for either, for both, or for partly
both. There are three cases, ordered from least to most favourable to the micro bulk:
* (A) a macro bulk with micro storage: many a/b pairs on brane sheets (the archipelago reading);
* (B) a near-infinite expanse with one a/b pair somewhere in it;
* (C) the bulk as a 12D spherical container whose membrane is the transit cell (the dyad reading).

Prop. 4's limit `L/ℓ → ∞` covers A and B. C is finite, which is row 2 of the paper's Sec. IV table:
a finite bulk "can retain L-dependence". C is covered instead by its own identification: a and b
are co-located and separated only by `ℓ_min` along `Ŷ` (Prop. 3), so the extent a transit crosses
is the floor itself. `MicroControlled` is the disjunction of the two branches. The disjunction is
inclusive, which is the "partly both" of case A.

**Duality** (Sec. IV, T-duality [10]). For closed strings on a circle, no spectrum separates radius
`R` from radius `α'/R`, and every radius below the self-dual `√α'` has its twin above it. Where the
duality holds, the macro/micro question cannot be settled by measurement. That is the formal content
of "could not rule it out".

Not certified: the postulates, Prop. 3's identification used by case C, and the cited string
spectrum. These are inputs.
-/

namespace Lax626542Proofs

open Real Filter Topology

/-! ## Prop. 4 widened to every reading -/

/-- A kernel `K` over bulk extents is micro-controlled, with local value `Kloc`, floor `ℓ` and
crossed extent `L₀`, if either:
* the extent crossed is the floor itself (case C); or
* the kernel tends to its local value as the extent grows (cases A and B, Eq. (9)). -/
def MicroControlled (K : ℝ → ℂ) (Kloc : ℂ) (ℓ L₀ : ℝ) : Prop :=
  L₀ = ℓ ∨ Tendsto K atTop (𝓝 Kloc)

/-- Cases A and B: Prop. 4's conditions (a fixed local part, plus boundary terms that vanish with
the extent) give micro control, whatever extent is crossed. -/
theorem local_conditions_control {K B : ℝ → ℂ} {Kloc : ℂ} (ℓ L₀ : ℝ) (hK : ∀ L, K L = Kloc + B L)
    (hB : Tendsto B atTop (𝓝 0)) : MicroControlled K Kloc ℓ L₀ := by
  right
  rw [show K = fun L => Kloc + B L from funext hK]
  simpa using (tendsto_const_nhds (x := Kloc)).add hB

/-- Case C: when the extent crossed is the floor, the kernel is micro-controlled, whatever it is. -/
theorem container_control (K : ℝ → ℂ) (Kloc : ℂ) (ℓ : ℝ) : MicroControlled K Kloc ℓ ℓ :=
  Or.inl rfl

/-- The predicate can fail (row 2 of the Sec. IV table). A recurrent mode `a e^{iL}` with `a ≠ 0`
keeps the kernel moving with the extent forever. Away from the floor, the bulk then is not
micro-controlled. -/
theorem recurrent_not_controlled {Kloc a : ℂ} {ℓ L₀ : ℝ} (ha : a ≠ 0) (hL : L₀ ≠ ℓ) :
    ¬ MicroControlled (fun L : ℝ => Kloc + a * Complex.exp ((L : ℂ) * Complex.I)) Kloc ℓ L₀ := by
  rintro (h | h)
  · exact hL h
  · have h1 : Tendsto (fun L : ℝ => a * Complex.exp ((L : ℂ) * Complex.I)) atTop (𝓝 0) := by
      simpa using h.sub_const Kloc
    have hc : (fun L : ℝ => ‖a * Complex.exp ((L : ℂ) * Complex.I)‖) = fun _ => ‖a‖ := by
      funext L; rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    have h2 := h1.norm
    rw [hc, norm_zero] at h2
    exact ha (norm_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds h2))

/-! ## T-duality: the macro/micro question has no spectral answer -/

/-- Mass squared of a closed bosonic string on a circle of radius `R`, with momentum `n`, winding
`w` and oscillator levels `N`, `Ñ` [10]. -/
noncomputable def massSq (α' R : ℝ) (n w : ℤ) (N Ñ : ℕ) : ℝ :=
  ((n : ℝ) / R) ^ 2 + ((w : ℝ) * R / α') ^ 2 + 2 / α' * ((N : ℝ) + Ñ - 2)

/-- The spectrum: masses of all level-matched states, `N − Ñ = n w`. -/
def spectrum (α' R : ℝ) : Set ℝ :=
  {m | ∃ (n w : ℤ) (N Ñ : ℕ), (N : ℤ) - Ñ = n * w ∧ m = massSq α' R n w N Ñ}

/-- Under `R ↦ α'/R`, exchanging momentum and winding preserves each mass. -/
theorem massSq_dual {α' R : ℝ} (hα : α' ≠ 0) (hR : R ≠ 0) (n w : ℤ) (N Ñ : ℕ) :
    massSq α' (α' / R) w n N Ñ = massSq α' R n w N Ñ := by
  unfold massSq; field_simp; ring

/-- The spectra at `R` and `α'/R` are the same set: no spectrum tells them apart. -/
theorem spectrum_dual {α' R : ℝ} (hα : α' ≠ 0) (hR : R ≠ 0) :
    spectrum α' (α' / R) = spectrum α' R := by
  ext m; constructor
  · rintro ⟨n, w, N, Ñ, hlm, rfl⟩
    exact ⟨w, n, N, Ñ, by rw [hlm, mul_comm], massSq_dual hα hR w n N Ñ⟩
  · rintro ⟨n, w, N, Ñ, hlm, rfl⟩
    exact ⟨w, n, N, Ñ, by rw [hlm, mul_comm], (massSq_dual hα hR n w N Ñ).symm⟩

/-- Every radius below the self-dual `√α'` has its dual above it: micro in one frame is macro in
the other. -/
theorem dual_crosses {α' R : ℝ} (hα : 0 < α') (hR : 0 < R) : R < √α' ↔ √α' < α' / R := by
  have hs := Real.sqrt_pos.mpr hα
  have hsq := Real.mul_self_sqrt hα.le
  rw [lt_div_iff₀ hR]
  constructor <;> intro h <;> nlinarith

/-! ## The paper in one proposition -/

/-- **Micro-Driven Bulk Transit.**
1. *Width* (Postulate 1, Cor. 1): under a floor `ℓ > 0`, no sequence of admissible states
   concentrates at a point.
2. *Fee* (Eqs. (5), (7′), Cors. 2 and 4): across any gap, the fastest transit over every genuine
   two-level mixture is `πħ/|E₁ − E₀|`. Only the equal split attains it, and at the split the dyad
   first reaches an orthogonal state at exactly that time.
3. *Calibration* (Eq. (19), Sec. VII): the Casimir–vacuum balance has exactly one positive root,
   `ℓ_min`, between 52.8 and 52.9 μm.
4. *Every reading* (Prop. 4 widened):
   * under Prop. 4's conditions the kernel is micro-controlled (cases A, B);
   * at the floor it is micro-controlled whatever the kernel (case C);
   * a recurrent mode away from the floor is not, so the condition is a real constraint.
5. *Duality* (Sec. IV, [10]): radii `R` and `α'/R` have the same spectrum, and every radius below
   `√α'` has its twin above it. -/
def MicroBulkTransit : Prop :=
  (∀ ℓ : ℝ, 0 < ℓ → ∀ m s : ℕ → ℝ, (∀ n, ℓ ^ 2 ≤ s n - m n ^ 2) → ∀ y₀,
      ¬ Tendsto (fun n => Transit.meanSqAbout (m n) (s n) y₀) atTop (𝓝 0)) ∧
  (∀ ħ E₀ E₁ : ℝ, 0 < ħ → E₁ ≠ E₀ →
      IsLeast {τ | ∃ p₀, 0 < p₀ ∧ p₀ < 1 ∧ τ = Transit.tauQSL ħ p₀ (1 - p₀) E₀ E₁}
        (π * ħ / |E₁ - E₀|) ∧
      (∀ p₀, 0 < p₀ → p₀ < 1 →
        (Transit.tauQSL ħ p₀ (1 - p₀) E₀ E₁ = π * ħ / |E₁ - E₀| ↔ p₀ = 1 / 2)) ∧
      Dyad.R (1 / 2) (1 / 2) E₀ E₁ ħ (π * ħ / |E₁ - E₀|) = 0 ∧
      ∀ t, 0 ≤ t → t < π * ħ / |E₁ - E₀| → 0 < Dyad.R (1 / 2) (1 / 2) E₀ E₁ ħ t) ∧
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

/--
---
conclusion: Lax626542.MicroBulkTransit.micro_bulk_transit
---
The proof assembles the width-floor, transit-time, calibration, micro-control,
and T-duality results proved in the accompanying modules.
-/
theorem micro_bulk_transit : MicroBulkTransit := by
  refine ⟨fun ℓ hℓ m s h y₀ => Transit.no_concentration hℓ h y₀,
    fun ħ E₀ E₁ hħ hE => ⟨⟨⟨1 / 2, by norm_num, by norm_num, ?_⟩, ?_⟩, ?_, Dyad.first_zero hħ hE⟩,
    fun ℓ hℓ => ?_, lmin_bounds.1, lmin_bounds.2,
    fun K B Kloc ℓ L₀ hK hB => local_conditions_control ℓ L₀ hK hB,
    container_control, fun Kloc a ℓ L₀ ha hL => recurrent_not_controlled ha hL,
    fun α' R hα hR => ⟨spectrum_dual hα.ne' hR.ne', dual_crosses hα hR⟩⟩
  · rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, Transit.tauQSL_half]
  · rintro τ ⟨p₀, h0, h1, rfl⟩
    exact Transit.tauQSL_ge ħ p₀ (1 - p₀) E₀ E₁ hħ (by ring) h0 (by linarith) hE
  · intro p₀ h0 h1
    exact Transit.tauQSL_eq_iff ħ p₀ (1 - p₀) E₀ E₁ hħ (by ring) h0 (by linarith) hE
  · rw [Calibration.balance_iff (by unfold c; norm_num) (by unfold G; norm_num)
      (by unfold Lam; norm_num) hℓ]
    exact Calibration.lmin_unique hℓ

end Lax626542Proofs
