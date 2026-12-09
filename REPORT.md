# ExactOptimalityP10 — research report (2026-12-02)

## RESULT

**Status: AXIOM-AUDITED** (journal status `PROVED_PENDING_RESEARCH_REVIEW`, checkpoint S0009). The compile passed with no errors and no warnings. The strict check passed: `verify.sh` 0, `audit_theorem.sh` 0, independent raw `#print axioms` 0, raw report present. The axioms are exactly `[propext, Classical.choice, Quot.sound]`. RESEARCH-REVIEWED is not claimed: it requires your review. Nothing is committed to Git.

**Main theorem** (`P10Main.lean`, one self-contained file that imports only Mathlib):

```lean
theorem P10Optimality.exact_p10_global_optimality : IsLeast {s : ℝ | FeasibleSquare s} rStar
```

together with the two required component statements:

```lean
theorem P10Optimality.upper_bound : FeasibleSquare rStar
theorem P10Optimality.global_lower_bound (s : ℝ) (hs : FeasibleSquare s) : rStar ≤ s
```

## 1. Claim (frozen at intake, journal entry 4)

Ten closed disks share a radius `s`. Their centers `c : Fin 10 → ℝ × ℝ` are unrestricted in the plane, and repeats are allowed, so this covers "at most ten disks". The claim: the least `s` for which they cover the closed unit square `Q = [0,1]²` is `rStar = (4√3 − 3)/18 ≈ 0.218233`, and this least value is attained.

- Distances are explicit squared Euclidean distances.
- Feasibility requires `0 ≤ s`.
- No uniqueness, non-attainment or published optimality result is assumed.

## 2. Exact Lean definitions (verbatim from `THEOREM_SPEC.md`)

```lean
abbrev Point := ℝ × ℝ
def sqDist (x c : Point) : ℝ := (x.1 - c.1)^2 + (x.2 - c.2)^2
def InSquare (x : Point) : Prop := 0 ≤ x.1 ∧ x.1 ≤ 1 ∧ 0 ≤ x.2 ∧ x.2 ≤ 1
def Covers (s : ℝ) (c : Fin 10 → Point) : Prop :=
  ∀ x : Point, InSquare x → ∃ i : Fin 10, sqDist x (c i) ≤ s^2
def FeasibleSquare (s : ℝ) : Prop := 0 ≤ s ∧ ∃ c : Fin 10 → Point, Covers s c
noncomputable def rStar : ℝ := (4 * Real.sqrt 3 - 3) / 18
```

The only difference from the specification is the compilation marker `noncomputable` on `rStar`. It does not change the term.

## 3. Proof structure (all parts kernel-checked in `P10Main.lean`)

| Stage | Content | Key declarations | Component status |
|---|---|---|---|
| A | Exact constants: `rStar² = a² + 1/36`, `rStar + 2a = 1/2`, `rStar < rBar = 0.21824 < 11/50`. Projection onto Q preserves coverage. | `rStar_sq`, `rStar_lt_rBar`, `project_cover` | AXIOM-AUDITED (S0001) |
| B | Upper bound: explicit ten centers. Affine seams cover each vertical segment, without square-root concavity. | `upper_bound` | AXIOM-AUDITED (S0002) |
| E | Vertex lemma: a feasible region cut out by disks and half-planes has a lexicographically maximal point, which is a corner, a disk–line point, a two-circle intersection or a rightmost disk point. | `vertex` | AXIOM-AUDITED (S0003) |
| F | Proved-sound kernel checker for exclusion certificates. Ingredients: rounding of circle–circle, circle–line and rightmost candidates to integers within 2 units per coordinate; generation completeness; packed per-cell dominance by mask tries (SWAR); refutation of the finite mask relaxation (`refute`); and the chunked refutation (`refuteC`, `chunk_sound`). | `cell_sound`, `inst_sound`, `refute_sound`, `refuteC_sound`, `inst_soundF` | AXIOM-AUDITED (S0003–S0005); `F_cut` checked in this final file |
| G1 | Corner certificate: E in `[0,rBar]²` is impossible (209 witnesses). | `P10Cert.G1excl` | AXIOM-AUDITED (S0004) |
| G2 | Side certificate: E in `[0,rBar] × [rBar,1/2]` is impossible (349 witnesses). | `P10Cert.G2excl` | AXIOM-AUDITED (S0005) |
| D | Analytic profile bound: inside a horizontal product neighborhood, with E separated from the boundary, `s ≥ rStar`. Uses the side-chord argument, moving witnesses and the twelve-edge Cauchy–Schwarz inequality. | `profile_H` | AXIOM-AUDITED (S0006) |
| H | The 18 product neighborhoods by an explicit formula (9 profiles, horizontal and transposed), bridged to `profile_H`. | `nbhd_bound` | AXIOM-AUDITED (S0007) |
| C | Labeling and reductions. An injective selection of anchor centers is completed to a bijection of `Fin 10`. Scaling to certificate coordinates. Dihedral symmetries with anchor relabeling. Boundary exclusion via G1/G2. Quadrant reduction to `E ∈ (rBar, 1/2]²`. Then either a neighborhood applies (`nbhd_bound`) or every layout box is violated (G3). | `label`, `E_interior`, `E_quadrant`, `lower_of_certs` | AXIOM-AUDITED (S0008) |
| G3 | Complement certificate: E in `[rBar,1/2]²` with every one of the 18 neighborhoods violated is impossible. Data: 1333 witnesses, 576 cells, 36,828 masks. The refutation is split into 74 chunk theorems. | `P10Cert.G3excl` | kernel-checked in `P10Main.lean` (S0009) |
| Assembly | `global_lower_bound := lower_of_certs bcerts G3 … G3excl`; `exact_p10_global_optimality := ⟨upper_bound, global_lower_bound⟩` | `Z_main.lean` | AXIOM-AUDITED (S0009) |

**Mathematical route.** Suppose `s < rStar`.
1. Project the centers into Q. Label them so that centers `0…8` cover the anchors `(i/2, j/2)`, using index `3i + j`. They are distinct, because anchors are at least 1/2 apart and `2s < 1/2`. The remaining center is E.
2. Scaling by 10⁶ (offset 2¹⁹) turns the labeled cover into a solution of each certificate's constraints, with coverage of the finite witness set monotone up to `rBar`.
3. The corner and side certificates, applied after reflections and transposition, place E strictly inside `(rBar, 1 − rBar)²`. Further reflections put E in `(rBar, 1/2]²`.
4. Either all ten centers lie in one of the 18 product neighborhoods, in which case the analytic profile bound gives `s ≥ rStar`, a contradiction; or each neighborhood has a strictly violated active box bound, which the complement certificate excludes.

## 4. Execution record

- **Environment.** `Lean (version 4.37.0-rc1, x86_64-unknown-linux-gnu, commit 0b77e12952ad39077d80d8bd6b66d601f225c321, Release)`; `Lake version 5.0.0-src+0b77e12`; Mathlib v4.37.0-rc1. All unchanged: no `lake update`, no toolchain or manifest edits.
- **File.** `P10Main.lean`, 21,114,362 characters, SHA-256 `5f0bfdd2468fe967aca2689647935e58c12587fe36168d5050081058eb866378`. Built by `generators/build.py` from `parts/` in this order: A_defs, B_upper, E_vertex, F_comp, F_bits, F_round, F_cell, F_csp, F_gen, F_inst, F_cut, D_side, D_bottom, D_profile, H_boxes, H_nbhd, H_all, C_reduce, G1_cert, G2_cert, G3_cert, Z_main. It contains 576 G3 cell theorems and 74 G3 chunk theorems.
- **Compile** (`run-00048`): `lake env lean Research/ExactOptimalityP10/P10Main.lean` exited 0, classified PASS, in 5,363 s. Output was empty: no errors and no warnings. Peak resident memory observed was about 11.3 GB (sequential elaboration, `Elab.async false`).
- **Strict check** (`researchctl check … --theorem P10Optimality.exact_p10_global_optimality`; three independent full compiles of the same source hash): **PASS: verify=0; audit=0; raw=0; raw-report=yes**.
  - `run-00049` `verify.sh`: `RESULT: PASSED (no errors or warnings)`.
  - `run-00050` `audit_theorem.sh`: `RESULT: PASSED (no unauthorized axioms)`.
  - `run-00051` raw `#print axioms`: exit 0, 5,051 s.
- **Formal checkpoint** S0009 and conclusion `proved` were recorded with `researchctl`. Project Lean sources total 41.7 MiB, under the 50 MiB snapshot cap.

## 5. Axioms

Complete raw output (`run-00051`):

```
'P10Optimality.exact_p10_global_optimality' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Audit result: PASSED. Policy: only `propext`, `Classical.choice`, `Quot.sound` are allowed. `P10Main.lean` contains no `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern` or `unsafe`, and no notation or macro. Nothing redefines `IsLeast`, `Real` or `Fin`. The only options set are `maxHeartbeats`, `maxRecDepth`, `Elab.async` and one `exponentiation.threshold`.

## 6. Fidelity review (Lean statement vs. frozen claim)

- **Objects.** `Point = ℝ × ℝ`; distance is the explicit squared Euclidean `sqDist`, not the sup metric of `ℝ × ℝ`; the square is closed; the disks are closed (`≤ s²`).
- **Centers.** `Fin 10 → Point` is unrestricted. Projection into Q happens inside the proof, not in the statement. Repeated centers are allowed.
- **Quantifiers.** `IsLeast S rStar` means `rStar ∈ S` (attainment, through the explicit cover of Stage B) and `∀ s ∈ S, rStar ≤ s` (global optimality over all radii and all center maps). This is exactly the frozen claim. No hypothesis was added and no statement was changed; the definitions are verbatim.
- **Edge cases.** `s < 0` is excluded by `FeasibleSquare`. `s = 0` (and every `s < rStar`) is refuted by `global_lower_bound`.
- **Certificates.** The certificates are data, untrusted, checked by the kernel through `decide +kernel` against checkers whose soundness is proved in Lean. The 18 neighborhoods and the certificate layouts share one definition (`layZ`/`layN`), so the analytic and finite parts refer to the same sets.

## 7. Limitations and trust base

- Trusted: the Lean 4.37.0-rc1 kernel (including its GMP-accelerated natural-number operations, used by `decide +kernel`), Mathlib v4.37.0-rc1, and the statement definitions above.
- The certificate generators (`generators/emit.py` and others, my own re-implementation from the handoff's data) are not trusted. Every datum they emit is re-checked by the kernel.
- The handoff ZIP's Python code was never executed. Its data files were read only as input to my own generators.
- The check is expensive. The single file takes about 85–90 minutes and about 13 GB to compile, and each strict-check pass compiles it again. In total that is about 4 hours for the strict check.
- The G3 refutation was first checked as one theorem: 1,220 s of kernel time and 140 GB of memory. It is now split into 74 chunks. Each chunk theorem starts from an explicit requirement vector `R` (`filtDoms doms0 R`) and stops at the requirement vectors of its sub-chunks. Soundness (`refuteC_sound`, `chunk_sound`) is proved in `F_cut.lean`. The earlier single-run `refute` and `inst_sound` are unchanged and still used by G1 and G2.
