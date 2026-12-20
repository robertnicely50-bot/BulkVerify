#!/usr/bin/env python3
"""Mutation tests for BulkVerify.

Each mutant falsifies one stated claim (a printed figure, a coefficient, a conclusion) in a
scratch copy of its module and must be REJECTED by Lean. An unmutated copy of every module is
compiled first as a control and must pass. A mutant counts as killed only on a printed Lean
error; a crash (no error message) is retried.

usage (from the project root, after `lake build`): python3 Scripts/mutants.py
"""
import pathlib, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor

ROOT = pathlib.Path(__file__).resolve().parent.parent
M = [  # (module, original text, mutated text, what the mutant claims)
 ("Constants", "lmin4 < 7.82e-18 := by", "lmin4 < 7.80e-18 := by", "l_min^4 below 7.80e-18"),
 ("Constants", "lmin < 5.29e-5 := by", "lmin < 5.28e-5 := by", "l_min below 5.28e-5"),
 ("Calibration", "(7.75e-18 : ℝ) ≤ lmin4 ∧ lmin4 < 7.85e-18", "(7.85e-18 : ℝ) ≤ lmin4 ∧ lmin4 < 7.95e-18",
  "printed l_min^4 ~ 7.9e-18 is the two-figure value"),
 ("Calibration", "riemannZeta (-1) = -1 / 12 := by", "riemannZeta (-1) = -1 / 6 := by", "zeta(-1) = -1/6"),
 ("Calibration", "lDE / lmin < 1.67 := by", "lDE / lmin < 1.60 := by", "l_DE/l_min below 1.60"),
 ("Calibration", "alphaReg 0.005 < 13.7079 := by", "alphaReg 0.005 < 13.7070 := by", "alpha_reg below 13.7070"),
 ("Calibration", "1 / √(2 * alphaReg 0.005) < 0.1910 := by", "1 / √(2 * alphaReg 0.005) < 0.1905 := by",
  "perturbative limit below 0.1905"),
 ("Calibration", "(h : dns x ≤ 0.0042) : x < 0.1238 := by", "(h : dns x ≤ 0.0042) : x < 0.1230 := by",
  "tilt limit below 0.1230"),
 ("Calibration", "    κ < 3.86e-27 := by", "    κ < 3.80e-27 := by", "kappa bound 3.80e-27"),
 ("Calibration", "ℓ < 2.04e-31 := by", "ℓ < 1.90e-31 := by", "l_eff bound 1.90e-31 m"),
 ("Transit", "= p₀ * p₁ * (E₁ - E₀) ^ 2 := by\n  obtain", "= p₀ * p₁ * (E₁ + E₀) ^ 2 := by\n  obtain",
  "Eq. (5) with (E1 + E0)"),
 ("Transit", "p₀ * p₁ = 1 / 4 ↔ p₀ = 1 / 2 := by", "p₀ * p₁ = 1 / 4 ↔ p₀ = 1 / 3 := by",
  "maximal variance at p0 = 1/3"),
 ("Structure", "    Even n := by", "    Odd n := by", "J^2 = -I forces odd dimension"),
 ("Dyad", "1 - 4 * p₀ * p₁ * Real.sin ((b - a) / 2) ^ 2 := by", "1 - 2 * p₀ * p₁ * Real.sin ((b - a) / 2) ^ 2 := by",
  "Eq. (29) with factor 2"),
 ("Dyad", "R (1 / 2) (1 / 2) E₀ E₁ ħ (π * ħ / |E₁ - E₀|) = 0 ∧", "R (1 / 2) (1 / 2) E₀ E₁ ħ (π * ħ / (2 * |E₁ - E₀|)) = 0 ∧",
  "first zero at pi hbar / (2 gap)"),
 ("Dyad", "rhoL (zzState (π / 4)) 0 1 = 0 := by", "rhoL (zzState (π / 8)) 0 1 = 0 := by", "one bit at lambda t/hbar = pi/8"),
 ("Dyad", "= (ρ * ((1 : Matrix m m ℂ) ⊗ₖ B)).trace := by", "= 2 * (ρ * ((1 : Matrix m m ℂ) ⊗ₖ B)).trace := by",
  "measurement on L doubles R's statistics"),
 ("Planck", "EP / (8 * π * kB) < 5.64e30 := by", "EP / (8 * π * kB) < 5.60e30 := by", "T below 5.60e30 K"),
 ("Planck", "5120 * π * tP < 8.68e-40 := by", "5120 * π * tP < 8.60e-40 := by", "lifetime below 8.60e-40 s"),
 ("Planck", "lP / lmin < 3.07e-31 := by", "lP / lmin < 3.00e-31 := by", "l_P/l_min below 3.00e-31"),
 ("Planck", "(Calibration.Hstar * (lP / GeVm)) < 2.66e-11 := by", "(Calibration.Hstar * (lP / GeVm)) < 2.60e-11 := by",
  "tilt at l_P below 2.60e-11"),
 ("Planck", "c ^ 3 / (2 * G * H0) < 9.25e52 := by", "c ^ 3 / (2 * G * H0) < 9.0e52 := by", "Hubble mass below 9.0e52 kg"),
 ("Planck", "lmin / c < 1.77e-13 := by", "lmin / c < 1.70e-13 := by", "tau_l below 1.70e-13 s"),
 ("Planck", "ell K (1.01 * ε) / ell K ε < 0.9976 := by", "ell K (1.01 * ε) / ell K ε < 0.9970 := by",
  "1% shift moves l_min by 0.3%"),
 ("Planck", "2 * π * hbar * c / (lmin * eV) < 0.0235 := by", "2 * π * hbar * c / (lmin * eV) < 0.0230 := by",
  "tachyon threshold below 0.0230 eV"),
 ("Planck", "(faces 2).card = 24", "(faces 2).card = 23", "tesseract has 23 squares"),
 ("Baseline", "r 1.2e14 < 0.235 := by", "r 1.2e14 < 0.230 := by", "r(1.2e14 GeV) below 0.230"),
 ("Baseline", "r (HAs ε) = 16 * ε := by", "r (HAs ε) = 8 * ε := by", "r = 8 eps"),
 ("Baseline", "HAs 0.005 < 7.02e13 := by", "HAs 0.005 < 6.9e13 := by", "H from A_s below 6.9e13 GeV"),
 ("Baseline", "Hmax < 4.71e13 := by", "Hmax < 4.60e13 := by", "H_max below 4.60e13 GeV"),
 ("Baseline", "κ < 9.85e-27 := by", "κ < 9.0e-27 := by", "kappa at H_max below 9.0e-27"),
 ("Baseline", "ε < 0.00225 := by", "ε < 0.002 := by", "v4: the tensor bound forces eps below 0.002"),
 ("Baseline", "HAs 0.00225 = Hmax", "HAs 0.0025 = Hmax", "v4: eps = 0.0025 sits at H_max"),
 ("Baseline", "Calibration.alphaReg 0.00225 < 30.4621 := by", "Calibration.alphaReg 0.00225 < 30.4610 := by", "v4: alpha_reg below 30.4610"),
 ("Baseline", "κ * lmin < 5.22e-31 ∧", "κ * lmin < 5.0e-31 ∧", "v4: l_eff bound 5.0e-31 m"),
 ("Baseline", "Calibration.dns (Hmax * (lP / GeVm)) < 4.1e-12 := by", "Calibration.dns (Hmax * (lP / GeVm)) < 4.05e-12 := by", "v4: tilt at l_P below 4.05e-12"),
 ("Constructs", '= ct ^ 2 - x ^ 2 := by', '= ct ^ 2 + x ^ 2 := by', 'the boost keeps (ct)^2 + x^2'),
 ("Constructs", '(By * Bx) 1 2 = 0 := by', '(By * Bx) 1 2 = 9 / 16 := by', 'boosts along x and y commute'),
 ("Constructs", '(Bx * By) 1 2 ≠ (Bx * By) 2 1 := by', '(Bx * By) 1 2 = (Bx * By) 2 1 := by', 'two boosts compose to a pure (symmetric) boost'),
 ("Constructs", '12 * 11 / 2 = 66 ∧', '12 * 11 / 2 = 56 ∧', 'SO(10,2) has 56 parameters'),
 ("Constructs", '(rot θ).det = 1 := by', '(rot θ).det = -1 := by', 'a rotation has determinant -1'),
 ("Constructs", 'rot π = -1 := by', 'rot π = flipT2 := by', 'the half-turn flips only the second time'),
 ("Constructs", 'Complex.I)) = -1 := by', 'Complex.I)) = 1 := by', "no sign flip at the transit time (7')"),
 ("Constructs", '= Module.finrank K (LinearMap.ker P) := by', '= Module.finrank K (LinearMap.ker P) + 1 := by', 'a transform hides one more direction'),
 ("Constructs", '(h : d * k < N)', '(h : d * k ≤ N)', 'N/d views still leave two configurations indistinguishable'),
 ("Constructs", '∃ h t₂ : ℝ, r ^ 2 + h ^ 2 = t ^ 2 + t₂ ^ 2', '∃ t₂ : ℝ, r ^ 2 = t ^ 2 + t₂ ^ 2', 'the second time alone covers every shadow'),
 ("Constructs", '= 1 + (dt₂ / dt₁) ^ 2 - w / dt₁ ^ 2', '= 1 + (dt₂ / dt₁) ^ 2 + w / dt₁ ^ 2', 'space arms steepen the slope'),
 ("Constructs", 't < r ∧ r - t ≤ τ ∧', 't < r ∧ r - t ≤ τ / 2 ∧', 'the rounded tip is within tau/2 of the cone'),
 ("Constructs", '(1.39e-5 : ℝ) < (lmin / 0.01)', '(1.50e-5 : ℝ) < (lmin / 0.01)', 'early arrival 1.5e-5 at 1 cm (the 54 um figure)'),
 ("Constructs", '2 ^ j * wl / d₀ < 2 ^ k * wl / d₀', '2 ^ k * wl / d₀ < 2 ^ j * wl / d₀', "a later step's side spot is nearer the centre"),
 ("Constructs", '2 * (2 + 1) + 1 = 7', '2 * (2 + 1) + 1 = 9', 'three readings give 9 distinct spots'),
 ("Constructs", '(3 + 6, 1 + 2) ≠ (10, 2)', '(3 + 6, 1 + 2) = (10, 2)', '4 + 6 + 2 with two pole times is (10,2)'),
 ("Constructs", '√(1 - 1 / 1.1) < 0.3016', '√(1 - 1 / 1.1) < 0.3010', 'lapse at 1.1 r_s below 0.3010'),
 ("Constructs", '∀ t, Dyad.R (1 / 2) (1 / 2) E₀ E₁ ħ t = 1 :=', '∀ t, Dyad.R (1 / 2) (1 / 2) E₀ E₁ ħ t = 0 :=', 'equal sector shares still let the dyad cycle to zero'),
 ("Constructs", '    (Λ *ᵥ X) ⬝ᵥ (η *ᵥ (Λ *ᵥ X)) = X ⬝ᵥ (η *ᵥ X) := by', '    (Λ *ᵥ X) ⬝ᵥ (η *ᵥ (Λ *ᵥ X)) = -(X ⬝ᵥ (η *ᵥ X)) := by', 'an orientation turns the shell inside out'),
    ("Constructs", '√(1 - rs / r) < f ↔ r < rs / (1 - f ^ 2)', '√(1 - rs / r) < f ↔ r < rs / (1 - f)', 'the time floor threshold without the square'),
    ("Constructs", '(lmin / c) / (2 * rs / c) = lmin / (2 * rs)', '(lmin / c) / (2 * rs / c) = lmin / rs', 'the time and length floors differ by 2'),
    ("Constructs", ' = -w ^ 2 := by', ' = w ^ 2 := by', 'the shell thickness is spacelike'),
    ("Constructs", '    v 9 ^ 2 + v 10 ^ 2 + v 11 ^ 2) := by', '    v 9 ^ 2 + v 10 ^ 2 - v 11 ^ 2) := by', 'the shell keeps both times'),
    ("Constructs", 'both U (U.map star) (evenPair c) = evenPair c', 'both U U (evenPair c) = evenPair c', 'b need not mirror the orientation of a'),
    ("Constructs", '(rot θ)ᵀ) 0 1 = 0) ↔ a = b := by', '(rot θ)ᵀ) 0 1 = 0) ↔ a = -b := by', 'opposite weights also have no preferred branches'),
    ("Constructs", "u i * v j) ↔ α * β = 0 := by", "u i * v j) ↔ α * β ≠ 0 := by", 'a definite a also becomes entangled'),
    ("Constructs", 'HasSum (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1)) 1 := by', 'HasSum (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1)) 2 := by', 'the halving cascade spends twice the budget'),
    ("Constructs", '1 / 2 * sin θ ^ 2 = 1 / 2 := by', '1 / 2 * sin θ ^ 2 = 1 / 3 := by', 'the orientation tilts the even split'),
    ("Constructs", "jointStep U (fun t : Fin (n + 1) => U^[t.val] ψ₀) = fun t => U^[t.val] ψ₀ := by", "jointStep U (fun t : Fin (n + 1) => U^[t.val] ψ₀) = fun _ => ψ₀ := by", 'nothing changes inside either'),
    ("Constructs", 'StrictMono fun L : ℝ => π * ħ / (Δ₀ * Real.exp (-(κ * L)))', 'StrictAnti fun L : ℝ => π * ħ / (Δ₀ * Real.exp (-(κ * L)))', 'popping farther is faster'),
    ("Constructs", 'Complex.exp (-(((E₀ + k * Δ) * (2 * π * ħ / Δ) / ħ : ℝ) : ℂ) * Complex.I) =', 'Complex.exp (-(((E₀ + k * Δ) * (π * ħ / Δ) / ħ : ℝ) : ℂ) * Complex.I) =', 'all levels return together at half the period'),
    ("Constructs", '    k / (R ^ n * r ^ 2) < k / r ^ (n + 2) := by', '    k / r ^ (n + 2) < k / (R ^ n * r ^ 2) := by', 'gravity is weaker below the floor'),
 ("Constructs", "theorem odd_rotation_keeps_an_axis {n : ℕ} (hn : Odd n)", "theorem odd_rotation_keeps_an_axis {n : ℕ} (hn : Even n)",
  "every rotation keeps an axis in even dimension too"),
 ("Constructs", "Complex.exp (θ * Complex.I) • v = v ↔ ∃ m : ℤ, θ = m * (2 * π) := by", "Complex.exp (θ * Complex.I) • v = v ↔ ∃ m : ℤ, θ = m * π := by",
  "the even turn brings every direction back at half a turn"),
 ("Constructs", "{r θ : ℝ} (hr : Irrational r)", "{r θ : ℝ} (hr : r ≠ 1)", "any two different rates never return together"),
 ("Constructs", "Complex.exp (-(((Δ + ℓ + 2 * n) * (2 * π) : ℝ) : ℂ) * Complex.I) =", "Complex.exp (-(((Δ + ℓ + 2 * n) * π : ℝ) : ℂ) * Complex.I) =",
  "the AdS modes return together at half a turn"),
 ("Constructs", "(hswap : ∀ i j, H.submatrix (Equiv.swap i j) (Equiv.swap i j) = H)", "(hswap : ∀ i, H.submatrix (Equiv.swap i i) (Equiv.swap i i) = H)",
  "reversing directions alone forces one stiffness"),
 ("Constructs", "Complex.exp (-((((N : ℝ) + d / 2) * (2 * π) : ℝ) : ℂ) * Complex.I) = 1 ↔ Even d := by", "Complex.exp (-((((N : ℝ) + d / 2) * (2 * π) : ℝ) : ℂ) * Complex.I) = 1 ↔ Odd d := by",
  "the whole turn returns exactly in odd dimension"),
 ("Constructs", "= -R ^ 2 ∧ tanh (ρ / 2) < 1 := by", "= R ^ 2 ∧ tanh (ρ / 2) < 1 := by", "the frozen picture lies on a spacelike shell"),
 ("Constructs", "m n ≤ f ^ n * m 0 := by", "m n ≤ f ^ (n + 1) * m 0 := by", "content falls one generation faster than 12(8) allows"),
 ("Constructs", "m 7 < 2 := lineage_below", "m 6 < 2 := lineage_below", "today's figures end every lineage by depth 6"),
 ("Constructs", "m 75 < 2 := lineage_below", "m 74 < 2 := lineage_below", "the even split ends every lineage by depth 74"),
 ("Constructs", "0.9996 * ∑ d ∈ Finset.range n, c d ≤ c 0", "0.9997 * ∑ d ∈ Finset.range n, c d ≤ c 0", "the top holds 99.97% of every tree"),
 ("Constructs", "lifeKg 12.7 < lmin / c ∧", "lifeKg 12.9 < lmin / c ∧", "a 12.9 kg horizon lives less than tau_l on our clock"),
 ("Constructs", "(hs : 3 ≤ s.card) (hm : ∀ i ∈ s, M ≤ c i)", "(hs : 2 ≤ s.card) (hm : ∀ i ∈ s, M ≤ c i)", "two full-size accounts already overflow the budget"),
 ("MicroBulk", "p₀ = 1 / 2)) ∧", "p₀ = 1 / 3)) ∧", "the one theorem: fastest transit at p0 = 1/3"),
 ("MicroBulk", "        (π * ħ / |E₁ - E₀|) ∧", "        (π * ħ / (2 * |E₁ - E₀|)) ∧", "the one theorem: minimum fee pi hbar / (2 gap)"),
 ("MicroBulk", "lmin < 5.29e-5 ∧", "lmin < 5.285e-5 ∧", "the one theorem: l_min below 52.85 um"),
 ("MicroBulk", "(hB : Tendsto B atTop (𝓝 0)) : MicroControlled", "(hB : Tendsto B atTop (𝓝 1)) : MicroControlled",
  "cases A/B: boundary terms that do not vanish still give micro control"),
 ("MicroBulk", "MicroControlled K Kloc ℓ ℓ :=", "MicroControlled K Kloc ℓ (2 * ℓ) :=", "case C: twice the floor is controlled for any kernel"),
 ("MicroBulk", "(ha : a ≠ 0) (hL : L₀ ≠ ℓ) :", "(ha : a ≠ 0) (hL : L₀ = ℓ) :", "a recurrent mode fails even at the floor"),
 ("MicroBulk", "massSq α' (α' / R) w n N Ñ = massSq α' R n w N Ñ", "massSq α' (α' / R) n w N Ñ = massSq α' R n w N Ñ",
  "duality preserves each mass without exchanging momentum and winding"),
 ("MicroBulk", "spectrum α' (α' / R) = spectrum α' R := by", "spectrum α' (α' / (2 * R)) = spectrum α' R := by", "the dual radius is alpha'/(2R)"),
 ("MicroBulk", "R < √α' ↔ √α' < α' / R := by", "R < √α' ↔ α' / R < √α' := by", "a micro radius has a micro dual"),
]

def compile_text(name, text, tries=3):
    for _ in range(tries):
        with tempfile.TemporaryDirectory() as d:
            p = pathlib.Path(d) / f"{name}.lean"; p.write_text(text)
            r = subprocess.run(["lake", "env", "lean", str(p)], cwd=ROOT, capture_output=True, text=True)
        out = r.stdout + r.stderr
        if r.returncode == 0:
            return "pass"
        if "error" in out:
            return "error"
    return "crash"

src = {m: (ROOT / "BulkVerify" / f"{m}.lean").read_text() for m in {x[0] for x in M}}
with ThreadPoolExecutor(4) as ex:
    controls = dict(zip(src, ex.map(lambda m: compile_text(m, src[m]), src)))
assert all(v == "pass" for v in controls.values()), controls
for mod, old, new, _ in M:
    assert src[mod].count(old) == 1, (mod, old)
with ThreadPoolExecutor(4) as ex:
    res = list(ex.map(lambda x: compile_text(x[0], src[x[0]].replace(old := x[1], x[2])), M))
for (mod, old, new, what), r in zip(M, res):
    print(f"{'KILLED' if r == 'error' else 'SURVIVED(' + r + ')':10s} {mod:12s} {what}")
killed = sum(r == "error" for r in res)
print(f"controls pass: {len(controls)} modules; mutants killed {killed}/{len(M)}")
sys.exit(0 if killed == len(M) else 1)
