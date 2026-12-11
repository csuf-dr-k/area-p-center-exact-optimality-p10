# Area p-Center Problem: Exact Global Optimality for p = 10

## Obtaining the repository

Clone the repository using Git, then follow the
independent verification instructions below.

```bash
git clone https://github.com/csuf-dr-k/area-p-center-exact-optimality-p10.git
cd area-p-center-exact-optimality-p10
```

Git, Elan and internet access for obtaining the pinned
Lean and Mathlib dependencies are required.

## Mathematical Result

The minimum radius required to cover the closed unit square
with ten congruent closed disks is exactly

$$
r_{10}^{*}=\frac{4\sqrt{3}-3}{18}\approx 0.218233513.
$$

The result establishes both a constructive upper bound and
a global lower bound, with disk centers unrestricted in
the Euclidean plane.

## Scope of the mathematical result

The authoritative Lean theorem establishes exact global
optimality for p = 10. The analytical finite-demand
perturbation proof in [FINITE_NONATTAINMENT.md](FINITE_NONATTAINMENT.md)
establishes that every finite demand set admits a radius strictly below
this exact optimum. Together they prove unconditional finite nonattainment.

Finite nonattainment itself is not formalized in Lean.
The historical exact-arithmetic exclusion certificates under `handoff/`
are an alternative computer-assisted proof of the global lower bound.
The final audit records their successful verification. Instructions to
recheck the saved certificates are in `FINITE_NONATTAINMENT.md`.

## Formal Verification

Main theorem: `P10Optimality.exact_p10_global_optimality`

- Lean compilation: PASS
- Strict verification: PASS
- Axiom audit: PASS
- Unauthorized axioms: None
- Independent research review: Pending

The theorem depends only on the standard axioms
`propext`, `Classical.choice`, and `Quot.sound`.

## Repository Structure

| Path | Description |
|---|---|
| `P10Main.lean` | Complete formally verified proof |
| `parts/` | Modular proof sources |
| `generators/` | Certificate generation and assembly |
| `handoff/` | Original specifications and reference data |
| `verification/` | Final verification and axiom-audit evidence |
| `REPORT.md` | Mathematical and verification report |

## Reproducibility

- Lean: v4.37.0-rc1
- Mathlib: v4.37.0-rc1
- Mathlib commit: `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`

After installing Lean through Elan, the intended
verification commands are:

    lake exe cache get
    lake env lean P10Main.lean

The original compilation required approximately 90 minutes.
The pinned standalone build configuration passed the reported clean-room verification of the baseline commit.


### Independent theorem and axiom inspection

For compilation and axiom inspection in one run,
use the following in place of the final
`lake env lean` command above.
The earlier certificate build, if required, must
already have completed.

The commands use a temporary Lean file and leave the
original verified source unchanged.

```bash
(
    set -e
    AUDIT=$(mktemp --suffix=.lean AuditXXXXXX)
    trap 'rm -f "$AUDIT"' EXIT
    cat P10Main.lean > "$AUDIT"

    cat >> "$AUDIT" <<'LEAN'

#check P10Optimality.exact_p10_global_optimality

#print axioms P10Optimality.exact_p10_global_optimality
LEAN

    lake env lean "$AUDIT"
)
```

The expected axiom dependencies for the principal theorems are:

```text
[propext, Classical.choice, Quot.sound]
```

No additional axioms or admitted proof obligations are expected.
In particular, an occurrence of `sorryAx` in the principal theorem
dependencies must not be accepted as a successful verification.

The `#check` commands display the formal mathematical statements.
The `#print axioms` commands report their transitive axiom
dependencies.

An ordinary compilation may produce no output when successful.
Check the process exit status and review any errors or warnings.
The axiom audit provides an additional independent check of the
assumptions underlying the stated results.


### Verified Source SHA-256

    5f0bfdd2468fe967aca2689647935e58c12587fe36168d5050081058eb866378

## Research Provenance

- Researcher: Pawel Kalczynski
- Institution: California State University, Fullerton
- Original repository: MathResearch
- Original project: Research/ExactOptimalityP10
- Original Git commit: ba90abc
- Final verified checkpoint: S0009
- Original research report: December 2, 2026

The verified proof source was preserved without modification.
Its SHA-256 integrity was confirmed during repository extraction.

The original research report is retained as a historical record.
Redundant checkpoints and archives are excluded from Git tracking.

## Publication scope and independent reproducibility

This repository is a curated academic reproducibility supplement,
not a complete chronological archive of the research process.

The authoritative mathematical sources and their required Lean
certificate modules have been preserved without modification.

The original research repositories and their historical Git
commits are maintained separately and privately.

Independent formal verification of exact global optimality requires only Lean, Mathlib,
Lake, and the supplied Lean source files. The analytical nonattainment proof
is in `FINITE_NONATTAINMENT.md`. Python, commercial
optimization solvers, AI systems, and custom verification
scripts are not required.

The optional computational generators and data are retained
for transparency and potential certificate regeneration.
Their complete standalone regeneration has not been tested.
Some retain paths and assumptions from the original environment.

Historical research reports and generator documentation may
refer to omitted intermediate files or original execution
logs. Such references do not imply additional requirements
for formal verification.

The original successful compilation and axiom-audit records
are supplied under the verification directories.

The baseline repository passed the reported clean-room compilation from a downloaded GitHub archive. Independent human mathematical review remains separate.

## Literature

See [REFERENCES.md](REFERENCES.md) for DOI links and
institutional publication records.

## Publication source integrity

From the repository root:

```bash
sha256sum -c provenance/authoritative_proofs.sha256
```

The original source repository commit is recorded in
[provenance/original_repository.txt](provenance/original_repository.txt).

Where available, the original unfiltered source manifests
are retained under provenance/ for historical comparison.
They may list intentionally omitted development materials.
The active source manifests cover the retained source files.

## Publication authors, citation and licensing

Pawel Kalczynski and Zvi Drezner — College of Business and Economics,
California State University-Fullerton, Fullerton, CA 92834, USA;
Jack Brimberg — Dept. of Mathematics & Computer Science,
Royal Military College of Canada, Kingston, ON, Canada.

Please use [CITATION.cff](CITATION.cff) to cite this repository.
Original software and formal proof sources are licensed under
[Apache-2.0](LICENSE); original mathematical documentation under
[CC BY 4.0](LICENSE-DOCS), subject to the scope and third-party exclusions
in [NOTICE](NOTICE).

The reported clean-room verification of the baseline commit passed; see [PROVENANCE.md](PROVENANCE.md). This is proof reverification, not a claim of complete historical certificate regeneration or independent referee review.
