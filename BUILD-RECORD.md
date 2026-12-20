# BUILD-RECORD

Executed 2026-12-13 on the author's machine (the 2026-12-07 record is superseded; the Constructs module was added on 2026-12-10, with its sections 10 to 15 that day, section 16 on 2026-12-11 and sections 23 and 24 on 2026-12-13, section 24 reworded the same day per report §25; Baseline extended for Bulk_v4's Sec. VIII, report §27; Constructs section 28, the ledger lemma, report §28).
Toolchain `leanprover/lean4:v4.35.0`; Mathlib `v4.35.0` (rev `56a005855ea17e0b0958f73ec801ae140b0a1679`).

## lake build

```
Build completed successfully (9056 jobs).
```

Zero errors and zero code warnings in the eight BulkVerify modules. Lake prints one packaging notice per module ("imports
`Mathlib` … designed for use with the module system"); it is not a warning in the code, and the seven earlier modules print it too.

## python3 Scripts/audit.py

```
Baseline     def                  6
Baseline     theorem              16
Calibration  def                  4
Calibration  noncomputable def    6
Calibration  theorem              36
Constants    def                  13
Constants    theorem              15
Constructs   def                  8
Constructs   noncomputable def    4
Constructs   structure            1
Constructs   theorem              55
Dyad         def                  1
Dyad         noncomputable def    3
Dyad         theorem              26
Planck       abbrev               1
Planck       def                  3
Planck       noncomputable def    6
Planck       theorem              35
Structure    def                  1
Structure    noncomputable def    3
Structure    theorem              13
Transit      def                  1
Transit      noncomputable def    1
Transit      theorem              15
modules 8, declarations 273, theorems 211
audit: all 211 theorems use only ['Classical.choice', 'Quot.sound', 'propext'] (or none)
```

## python3 Scripts/mutants.py

Each mutant falsifies one claim in a scratch copy of its module. Killed = Lean printed an error. Run under
`safe_run.sh --mem 14G`.

```
KILLED     Constants    l_min^4 below 7.80e-18
KILLED     Constants    l_min below 5.28e-5
KILLED     Calibration  printed l_min^4 ~ 7.9e-18 is the two-figure value
KILLED     Calibration  zeta(-1) = -1/6
KILLED     Calibration  l_DE/l_min below 1.60
KILLED     Calibration  alpha_reg below 13.7070
KILLED     Calibration  perturbative limit below 0.1905
KILLED     Calibration  tilt limit below 0.1230
KILLED     Calibration  kappa bound 3.80e-27
KILLED     Calibration  l_eff bound 1.90e-31 m
KILLED     Transit      Eq. (5) with (E1 + E0)
KILLED     Transit      maximal variance at p0 = 1/3
KILLED     Structure    J^2 = -I forces odd dimension
KILLED     Dyad         Eq. (29) with factor 2
KILLED     Dyad         first zero at pi hbar / (2 gap)
KILLED     Dyad         one bit at lambda t/hbar = pi/8
KILLED     Dyad         measurement on L doubles R's statistics
KILLED     Planck       T below 5.60e30 K
KILLED     Planck       lifetime below 8.60e-40 s
KILLED     Planck       l_P/l_min below 3.00e-31
KILLED     Planck       tilt at l_P below 2.60e-11
KILLED     Planck       Hubble mass below 9.0e52 kg
KILLED     Planck       tau_l below 1.70e-13 s
KILLED     Planck       1% shift moves l_min by 0.3%
KILLED     Planck       tachyon threshold below 0.0230 eV
KILLED     Planck       tesseract has 23 squares
KILLED     Baseline     r(1.2e14 GeV) below 0.230
KILLED     Baseline     r = 8 eps
KILLED     Baseline     H from A_s below 6.9e13 GeV
KILLED     Baseline     H_max below 4.60e13 GeV
KILLED     Baseline     kappa at H_max below 9.0e-27
KILLED     Baseline     v4: the tensor bound forces eps below 0.002
KILLED     Baseline     v4: eps = 0.0025 sits at H_max
KILLED     Baseline     v4: alpha_reg below 30.4610
KILLED     Baseline     v4: l_eff bound 5.0e-31 m
KILLED     Baseline     v4: tilt at l_P below 4.05e-12
KILLED     Constructs   the boost keeps (ct)^2 + x^2
KILLED     Constructs   boosts along x and y commute
KILLED     Constructs   two boosts compose to a pure (symmetric) boost
KILLED     Constructs   SO(10,2) has 56 parameters
KILLED     Constructs   a rotation has determinant -1
KILLED     Constructs   the half-turn flips only the second time
KILLED     Constructs   no sign flip at the transit time (7')
KILLED     Constructs   a transform hides one more direction
KILLED     Constructs   N/d views still leave two configurations indistinguishable
KILLED     Constructs   the second time alone covers every shadow
KILLED     Constructs   space arms steepen the slope
KILLED     Constructs   the rounded tip is within tau/2 of the cone
KILLED     Constructs   early arrival 1.5e-5 at 1 cm (the 54 um figure)
KILLED     Constructs   a later step's side spot is nearer the centre
KILLED     Constructs   three readings give 9 distinct spots
KILLED     Constructs   4 + 6 + 2 with two pole times is (10,2)
KILLED     Constructs   lapse at 1.1 r_s below 0.3010
KILLED     Constructs   equal sector shares still let the dyad cycle to zero
KILLED     Constructs   an orientation turns the shell inside out
KILLED     Constructs   the time floor threshold without the square
KILLED     Constructs   the time and length floors differ by 2
KILLED     Constructs   the shell thickness is spacelike
KILLED     Constructs   the shell keeps both times
KILLED     Constructs   b need not mirror the orientation of a
KILLED     Constructs   opposite weights also have no preferred branches
KILLED     Constructs   a definite a also becomes entangled
KILLED     Constructs   the halving cascade spends twice the budget
KILLED     Constructs   the orientation tilts the even split
KILLED     Constructs   nothing changes inside either
KILLED     Constructs   popping farther is faster
KILLED     Constructs   all levels return together at half the period
KILLED     Constructs   gravity is weaker below the floor
KILLED     Constructs   every rotation keeps an axis in even dimension too
KILLED     Constructs   the even turn brings every direction back at half a turn
KILLED     Constructs   any two different rates never return together
KILLED     Constructs   the AdS modes return together at half a turn
KILLED     Constructs   reversing directions alone forces one stiffness
KILLED     Constructs   the whole turn returns exactly in odd dimension
KILLED     Constructs   the frozen picture lies on a spacelike shell
KILLED     Constructs   content falls one generation faster than 12(8) allows
KILLED     Constructs   today's figures end every lineage by depth 6
KILLED     Constructs   the even split ends every lineage by depth 74
KILLED     Constructs   the top holds 99.97% of every tree
KILLED     Constructs   a 12.9 kg horizon lives less than tau_l on our clock
KILLED     Constructs   two full-size accounts already overflow the budget
controls pass: 8 modules; mutants killed 81/81
```

## 2026-12-20 release check

Toolchain `leanprover/lean4:v4.35.0`; Mathlib `v4.35.0`.

```
lake build
Build completed successfully (9057 jobs).

python3 Scripts/audit.py
modules 9, declarations 284, theorems 218
audit: all 218 theorems use only ['Classical.choice', 'Quot.sound', 'propext'] (or none)
```

The nine packaging notices about importing `Mathlib` without the module system are not code errors. This check supersedes the 2026-12-13 counts for release purposes; the earlier record remains above as history.
