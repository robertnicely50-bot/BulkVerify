# BulkVerify: Lean 4 checks for "Micro-Driven Bulk Transit"

Machine-checked proofs of the formulas of the Bulk paper:
- Equations (1)–(25) and Propositions 1–6 of the manuscript.
- Equations (26)–(36) and Propositions 7–13 of Sections X–XVI, folded into the manuscript as `Bulk_v4.md` (2026-12-13).
- Proposition 14 of `Bulk_v4.md` (closed-ledger lineages, Sec. XV): `Constructs.lineage_content_bound`, `Constructs.top_holds_most`
  and their numerical corollaries (report §23).
- The mathematical parts of the construct notes of 9–10 December 2026 (`../constructs/`), in the corrected form the
  referee report proposed as Proposition 14 (`Constructs`). That proposal is not folded; the manuscript's Proposition 14 is the
  lineage bound above. The construct notes are not part of the paper.

It uses Lean 4 `v4.35.0` with Mathlib `v4.35.0`.

## Build

```
lake exe cache get      # prebuilt Mathlib
lake build              # 9,057 jobs
python3 Scripts/audit.py     # axiom audit + declaration counts
python3 Scripts/mutants.py   # mutation tests
```

## What Lean certifies, and what it does not

Lean certifies the algebra, the calculus steps and the logic of each stated proposition. It also certifies the arithmetic of every printed number from its stated inputs.

It does not certify:
- the postulates;
- the physical identifications (Prop. 3, the conditions of Prop. 4, the "Reading" paragraphs);
- the cited theorems, which are used, not re-proved;
- the inputs themselves: the CODATA constants, `Λ`, `H_*`, `ε_*`, and the Planck and BICEP/Keck values.

No theorem uses `sorry` or `native_decide`. Every theorem depends only on Lean's three standard axioms (`Scripts/audit.py`).

## Where each formula is proved

**The paper in one proposition:** `MicroBulkTransit : Prop`, proved by `micro_bulk_transit` (`MicroBulk.lean`), in the
style of Mathlib's `RiemannHypothesis`. It has five parts:
1. the width floor (Cor. 1);
2. the fee: the fastest transit across a gap is πħ/|E₁−E₀|, attained only at the equal split, where the dyad first
   reaches an orthogonal state (Eqs. (5), (7′), Cors. 2 and 4);
3. the calibration: the balance's unique positive root, ℓ_min ∈ (52.8, 52.9) μm;
4. Prop. 4 widened to every bulk reading (`MicroControlled`):
   - Prop. 4's conditions control the kernel (macro bulk with micro storage; near-infinite expanse);
   - the 12D container, whose crossed extent is the floor (Prop. 3), is controlled;
   - a recurrent mode away from the floor is not;
5. T-duality: radii R and α'/R have the same closed-string spectrum (`spectrum_dual`), and every radius below √α' has its
   dual above it (`dual_crosses`).

| Paper | Statement | Lean |
|---|---|---|
| Eq. (1), Cor. 1 | spread about any point ≥ ℓ_min²; no sequence concentrates | `Transit.spread_ge_floor`, `Transit.no_concentration` |
| Eq. (2), Prop. 1 | the minimum-width state is regular | `Transit.min_width_regular` |
| Eqs. (3)–(4) | a pure state commuting with Ĥ is an eigenstate | `Transit.pure_stationary_is_eigen` |
| Eq. (5), Prop. 2 | ΔE² = p₀p₁(E₁−E₀)² > 0 | `Transit.variance_two_level`, `Transit.variance_pos` |
| Cor. 2 | maximal variance (E₁−E₀)²/4, only at p₀ = ½ | `Transit.variance_le_max`, `Transit.weight_product_eq_iff` |
| Eqs. (7), (7′) | πħ/(2ΔE) ≥ πħ/\|E₁−E₀\|, with equality iff p₀ = ½; diverges as p₀ → 0 | `Transit.tauQSL_ge`, `Transit.tauQSL_eq_iff`, `Transit.tauQSL_diverges` |
| Eq. (11), Postulate 3 | J² = −I exists on ℝ²ᴺ; on ℝⁿ it forces n even | `Structure.complex_structure_exists`, `Structure.even_of_complex_structure` |
| Eq. (12), Prop. 5 | complete pairing gives Λ_odd = 0 | `Structure.friction_complete` |
| Eq. (12′), Cor. 3 | Λ_odd ≥ m·min\|λ\|²; Λ_odd = 0 iff m = 0 | `Structure.friction_ge`, `Structure.friction_eq_zero_iff` |
| Requirement (ii), Prop. 11(4) | Tr(ΠρΠ†) ≤ 1 | `Structure.projected_mass_le_one` |
| Eq. (16) | probabilities sum to 1 | `Structure.born_sum_one` |
| Eqs. (17), (28) | thermal weights: positive, sum 1, Boltzmann ratios | `Structure.thermal_*` |
| Eq. (18) | ζ(−1) = −1/12; Casimir energy −πħc/(24ℓ) | `Calibration.zeta_neg_one`, `Calibration.casimir` |
| Eq. (19) | balance ⇔ ℓ⁴ = π²Għ/(3Λc³); unique root; units m⁴ | `Calibration.balance_iff`, `Calibration.lmin_unique`, `Calibration.eq19_dimension` |
| Sec. VII numbers | ℓ_min, ℓ_DE, (ℓ_DE/ℓ_min)⁴ = 24/π, mm and Planck ratios | `lmin_bounds`, `Calibration.lDE_bounds`, `Calibration.ratio_pow4`, `Calibration.ratio_bounds`, `Calibration.mm_ratio`, `Calibration.planck_ratio` |
| Eq. (23) | α_reg ≈ 13.708, 2α_reg ≈ 27.416 | `Calibration.alphaReg_bounds`, `Calibration.two_alphaReg_bounds` |
| Eq. (24) | prefactor H²/(8π²ε); \|1 − i/kη\|²; first-order square | `Calibration.power_prefactor`, `Calibration.mode_factor`, `Calibration.first_order_square` |
| Eq. (25) | tilt = d/d ln k of the correction; ε_* cancels | `Calibration.tilt_derivative`, `Calibration.tilt_coefficient` |
| Sec. VIII bounds (Bulk_v3 baseline; Bulk_v4 uses `Baseline`) | perturbative limit ≈ 0.19; H_*ℓ_eff < 0.1238; κ < 3.86e-27; ℓ_eff < 2.04e-31 m; κ = 1 excluded | `Calibration.perturbative_iff`, `Calibration.perturbative_limit`, `Calibration.tilt_limit`, `Calibration.kappa_bound`, `Calibration.leff_bound`, `Calibration.unsuppressed_excluded`, `Calibration.printed_chain` |
| Eqs. (26)–(27), Prop. 7(1)–(3) | ρ_L = diag(p) for any phases; (Ĥ_L−Ĥ_R)Ψ = 0; E_tot = 2E_L; P(n) = pₙ | `Dyad.rhoL_dyad`, `Dyad.HL_sub_HR`, `Dyad.mean_L_eq_mean_R`, `Dyad.total_is_twice_one_side`, `Dyad.outcome_prob` |
| Prop. 7(4) | envariance argument; swap restores the dyad iff p₀ = p₁; fails at (0.7, 0.3) | `Dyad.envariance`, `Dyad.swap_restores_iff`, `Dyad.swap_fails_off_split` |
| Eq. (29), Cor. 4 | R(t) = 1 − 4p₀p₁ sin²; R = 0 iff the split; first zero at (7′); saturates MT | `Dyad.return_prob`, `Dyad.R_eq_zero_iff`, `Dyad.first_zero`, `Dyad.saturates_MT` |
| Prop. 8 | product states stay product; σz⊗σz gives one bit at π/4; no signalling | `Dyad.product_stays_product`, `Dyad.zz_rhoL`, `Dyad.zz_one_bit`, `Dyad.no_signalling` |
| Eq. (30), Prop. 9 | overlap Σ pₙe^{−iEₙt/ħ}; thermal form Z(β+it/ħ)/Z(β) | `Dyad.overlap`, `Dyad.overlap_thermal` |
| Prop. 10 | 8 lost dimensions (rank–nullity); P_W P_U = P_W | `Dyad.lost_dimensions`, `Dyad.kernel_dim`, `Dyad.nested_projections` |
| Eq. (31), Prop. 11(2) | E_P t_P = ħ; Planck-gap transit π t_P | `Planck.EP_mul_tP`, `Planck.planck_transit` |
| Cor. 5 | r_s = 2ℓ_P; S = 4π; k_BT = E_P/8π; lifetime 5120π t_P; values | `Planck.rs_planck`, `Planck.entropy_planck`, `Planck.temperature_planck`, `Planck.lifetime_planck`, `Planck.*_value` |
| Prop. 11(3) | ℓ_P/ℓ_min ≈ 3.1e-31; allowed; Δn_s ≈ 2.6e-11 | `Planck.subplanck_threshold`, `Planck.subplanck_allowed`, `Planck.tilt_at_planck` |
| Prop. 12(1) | exactly two dimensionless groups, tE/ħ and E/E_P | `Planck.dimensionless_iff`, `Planck.groups_independent` |
| Prop. 12(4) | M = c³/(2GH), 2GM/c² = c/H; 9.2e52 kg | `Planck.hubble_sphere`, `Planck.hubble_mass` |
| Eq. (35) | τ_ℓ ≈ 1.8e-13 s | `Planck.tau_floor` |
| Eq. (36), Prop. 12(6) | balance solved; reproduces (19); d ln ℓ/d ln ε = −¼; 1% → 0.25% | `Planck.ell_balances`, `Planck.ell_is_eq19`, `Planck.log_derivative`, `Planck.one_percent` |
| Prop. 12(7) | e^{ikt₂} shifts mass² by −k²; tachyons from 0.023 eV | `Planck.second_time_mode`, `Planck.tachyon_threshold` |
| Prop. 12(8) | total-conserving V keeps the split exact | `Planck.commute_diagonal`, `Planck.passive_split` |
| Eqs. (29) and (5), Prop. 13(1), (3) and (4) | (10,2) count; reset at 2πħ/gap; cycle iff ΔE² > 0 | `Planck.signature_count`, `Dyad.reset`, `Dyad.cycle_iff_gap` |
| Sec. XVI | tesseract 16/32/24/8, 8 edges per direction, χ = 0 | `Planck.tesseract_counts`, `Planck.edges_per_direction`, `Planck.tesseract_euler` |

`Constructs` checks the construct notes (`../constructs/REFEREE-2026-12-10.md`), not the paper:

| Note | Statement | Lean |
|---|---|---|
| Lorentz note | the boost keeps (ct)² − x²; rapidities add in one plane | `Constructs.boost_keeps_interval`, `Constructs.boost_add` |
| Lorentz note | boosts along x and y do not commute; their product is not symmetric (boost + rotation); 66 = 45 + 20 + 1 | `Constructs.Bx_By_lorentz`, `Constructs.boosts_do_not_commute`, `Constructs.product_not_symmetric`, `Constructs.so_10_2_parameters` |
| Lorentz note | no rotation flips one time alone; the half-turn flips both; phase −1 at (7′) | `Constructs.no_rotation_flips_one_time`, `Constructs.half_turn_flips_both`, `Constructs.phase_flips_at_transit` |
| Lorentz note, proposed Prop. 14(1) | overlap ⇔ difference in Λ⁻¹ ker P; an invertible transform keeps the hidden count | `Constructs.overlap_iff_kernel`, `Constructs.hidden_count_conserved` |
| Light-cone note A, proposed Prop. 14(4) | unconstrained shadow is all of 3+1; slope formula; arms can cancel; rounded tip r² − t² = τ²; early arrival 1.40e-5 / 1.40e-9 | `Constructs.shadow_is_everything`, `Constructs.slope_formula`, `Constructs.arms_can_cancel`, `Constructs.rounded_tip`, `Constructs.early_arrival` |
| Light-cone note B, proposed Prop. 14(5) | dk < N views of dimension d cannot separate all configurations (12D: three 4D views or six sheets); three views suffice in 12D | `Constructs.views_needed`, `Constructs.three_views_suffice` |
| Lithography note | side spots distinct and outward; 2K + 3 distinct spots (7, not 9) | `Constructs.side_spots_distinct`, `Constructs.lithography_count` |
| Twelve-axis note | (3+6+1, 1+1) = (10,2), but (3+6, 1+2) ≠; lapse table | `Constructs.twelve_axis_count`, `Constructs.lapse_table` |
| Robert's bulk answer (report §8) | equal sector shares stop the cycle, so a, b are the sides; every orientation keeps the shell η(X,X) = −R² (AdS₁₁) | `Constructs.equal_sector_shares_stop_the_cycle`, `Constructs.orientation_keeps_the_shell` |
| Robert's second answers (report §9) | time floor: under one tick exactly inside r_s/(1 − f²); the time and length floors agree at Δt = 2r_s/c; the shell's thickness is timelike (a duration); the shell has one time (AdS₁₁, (10,1)) | `Constructs.time_floor_threshold`, `Constructs.floors_agree`, `Constructs.shell_thickness_is_timelike`, `Constructs.shell_has_one_time` |
| Robert's answer on sides (report §10) | at the even split every orientation of a (mirrored on b) keeps the pair, in any dimension; away from it the weights fix the branches | `Constructs.every_orientation_keeps_the_even_pair`, `Constructs.only_the_even_split_has_no_preferred_branches` |
| Robert's account of superposition (report §11) | meeting the horizon entangles only a superposition; a halving cascade of nested horizons spends exactly the budget; at the even split no orientation tilts the odds | `Constructs.interaction_entangles_only_a_superposition`, `Constructs.halving_cascade_closes`, `Constructs.orientation_does_not_pick_the_outcome` |
| Robert's timeless return (report §12) | a history that closes is still under the joint step: no rate for the whole, a rate only relative to a clock inside | `Constructs.history_is_still` |
| Robert's popping construct (report §13) | tunnelling time grows with distance in ordinary space; equally spaced levels all return at 2πħ/Δ; diluted gravity is weaker than the law below R | `Constructs.tunnelling_slows_with_distance`, `Constructs.equal_spacing_returns_together`, `Constructs.gravity_is_stronger_below_the_floor` |
| Robert's sphere picture (report §14) | in odd dimension every rotation keeps an axis; in even dimension the common turn moves every direction and returns all at 2π; rates in an irrational ratio never return together; the AdS normal modes Δ + ℓ + 2n all return after one turn of the two-time plane | `Constructs.odd_rotation_keeps_an_axis`, `Constructs.the_even_turn_moves_every_direction`, `Constructs.unequal_rates_never_return_together`, `Constructs.ads_modes_return_together` |
| Robert's frozen picture (report §15) | symmetry under swapping and reversing directions forces one stiffness, so one rate; with one rate the whole turn returns with phase exactly 1 iff the dimension is even; at fixed global time the shell is a ball (centre, ten arms, a rim never reached) | `Constructs.round_forces_one_stiffness`, `Constructs.whole_turn_returns_exactly_iff_even`, `Constructs.frozen_shell_is_a_ball` |
| Robert's count at the bulk (report §23) | under 12(8) a line of descent's content falls at least as fast as f•ⁿ; today's figures stop every line before depth 7, the even split before depth 75; counted by energy, the top of a tree holds at least 1 − f• (99.96% today) | `Constructs.lineage_content_bound`, `Constructs.lineage_below`, `Constructs.no_lineage_reaches_depth_seven`, `Constructs.even_split_ends_by_depth_75`, `Constructs.top_holds_most`, `Constructs.top_holds_most_today` |
| Robert's two times (report §24, worded in §25) | a horizon's lifetime on our clock (outside the hole) equals τ_ℓ between 12.7 and 12.9 kg; a comparison only | `Constructs.lifeKg`, `Constructs.lifetime_equals_tau_near_13_kg` |
| Robert's ledger (report §28; Bulk_v4 Prop. 15) | N disjoint accounts of at least m in a budget E satisfy Nm ≤ E; three side-sized accounts overflow the two-sided budget 2M | `Constructs.disjoint_accounts_bound`, `Constructs.full_size_accounts_overlap` |

Not formalized: the KAK decomposition of SO(10,2) (cited, Knapp 1996), and the readings of the notes.

`Baseline` holds Sec. VIII's baseline. Bulk_v3 used `H_* = 1.2e14 GeV`, `ε_* = 0.005`, which the module shows is excluded:
`r(1.2e14 GeV) ≈ 0.234`, above the tensor bound of 0.036, and `r = 16ε` when H is fixed by the amplitude, so ε_* = 0.005
gives r = 0.08. Bulk_v4 (2026-12-13) takes the edge of the allowed region:
- `eps_bound`, `HAs_at_eps_max`: the bound means ε_* < 0.00225, and ε_* = 0.00225 gives exactly H_max ∈ (4.70e13, 4.71e13) GeV.
- `alphaReg_v4`, `perturbative_limit_v4`: α_reg ≈ 30.46, perturbative limit ≈ 0.128.
- `Hl_unsuppressed_v4`, `hubble_length_v4`: H_max ℓ_min ≈ 1.3e25; 1/H_max ≈ 4.2e-30 m.
- `kappa_at_Hmax`, `leff_at_Hmax`: κ < 9.85e-27, ℓ_eff < 5.22e-31 m, under 3.23e4 Planck lengths.
- `tilt_at_planck_v4`: Prop. 11(3)'s tilt at ℓ_eff = ℓ_P is ≈ 4.1e-12.

## Not formalized, and why

- **Prop. 3 / Eq. (6):** an explicit identification. There is nothing to derive.
- **Prop. 4, Eqs. (8)–(10):** conditional on a model the paper leaves open.
- **Eqs. (13)–(15) and (20)–(22):** interface definitions and templates. The prefactor of (24) is checked.
- **The Mandelstam–Tamm inequality** [7, 26] and **Cramér–Wold** (Prop. 10(3)): cited, not re-proved. Lean proves the bound's arithmetic and that the dyad saturates it.
- **The physical formulas behind Corollary 5:** horizon entropy, Hawking temperature and evaporation time are inputs. Lean proves their values at the Planck mass.
- **"One bit" (Prop. 8):** certified as a maximally mixed one-sided state, `ρ_L = I/2`.

## Findings

1. **Sec. VII prints ℓ_min⁴ ≈ 7.9e-18 m⁴.** With Λ = 1.1e-52 m⁻² the value is between 7.81e-18 and 7.82e-18, so two figures give 7.8e-18 (`Calibration.lmin4_two_figures`). The value ℓ_min ≈ 5.3e-5 m is unaffected.
2. **The text rounds the tilt limit down.** It writes H_*ℓ_eff ≲ 0.12; the exact limit is 0.1238.
   - With the rounded value: κ ≈ 3.73e-27, the "3.7e-27" of Sec. XIV.
   - From the exact limit: κ < 3.86e-27.
   - Both satisfy "κ ≲ 4e-27".

## Release verification

The staged v0.1.0 source was rebuilt on 2026-12-20 with Lean/Mathlib `v4.35.0`: `lake build` completed successfully (9,057 jobs), and `Scripts/audit.py` reported 9 modules, 284 declarations, and 218 theorems, all depending only on `Classical.choice`, `Quot.sound`, and `propext` (or no axioms). The GitHub Actions workflow repeats the build and axiom audit on every push and pull request.

Licensed under Apache-2.0. Citation metadata is in `CITATION.cff`; Zenodo release metadata is in `.zenodo.json`.
