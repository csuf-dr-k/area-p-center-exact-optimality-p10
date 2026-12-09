# p=10 global exclusion — DRKS batch project, v2

## Research status

The conjectured exact radius is `(4 sqrt(3)-3)/18`. Non-attainment follows from the finite-demand perturbation theorem if unrestricted global optimality is established. Two boundary certificates have previously passed exact arithmetic verification. Eighteen product neighborhoods are resolved by an analytical lower bound. The remaining task is to exclude their complement. **The 621-point seed is feasible in the conservative relaxation; this is not a completed proof.** See `proof_notes.md`.

## Install and run (Ubuntu)

Extract the ZIP directly into your research `py` directory. The resulting folder is `p10_global_exclusion_drks_v2`, containing `requirements.txt` and `run_batch.sh` at its root. Do not add an extra directory level. No Dockerfile, Compose changes, host venv, Gurobi license, or Lean is required. The existing `drksreasearchstack` launcher pulls its configured image and installs the pinned NumPy dependency in a fresh container venv.

From the existing **stack directory**, execute (replace the example path with the actual absolute project path):

```bash
sudo ./run-project.sh /path/to/py/p10_global_exclusion_drks_v2 86400 8
```

Omit sudo if Docker access does not require it. Recommended first run: **8 CPUs, 86,400 seconds (24 hours)**, including setup, discovery, and verification. The stack controls the hard master timeout. The project uses `CPU_CORES` (or the cgroup quota when unavailable) to set process pool size; BLAS threads are set to one per process. There is no memory limit imposed by this project. Monitor memory as witness count increases; 16 CPUs may be useful if later enumeration is dominant and RAM permits. Do not start at 32: candidate generation, result merging, and combinatorial search remain partly serial. One job per host, per the stack contract.

The discovery cap defaults to 1000 additional iterations, 8 new witnesses per iteration; the optional `SOFT_SECONDS` default 0 means no internal soft deadline. Edit the default variables at the top of `run_batch.sh` if desired (or arrange to pass those environment variables through Compose; host exports alone may not reach the container). If editing a tracked file, regenerate `SOURCE_SHA256.txt` intentionally, or retain a copy of the original and record the change for audit. The hard Docker timeout always takes precedence. A 24-hour budget is an exploratory allocation, not an estimate of completion.

## Resume / checkpoints

Run the same launcher command on the same folder. The script copies the immutable seed only if `results/witness.txt` is absent. The witness is replaced atomically after every completed adaptive iteration. A hard timeout can lose the work of the current iteration but preserves the last completed witness. A temporary `.tmp` file may remain after SIGKILL; it is not used as a checkpoint.

If discovery succeeds, a source-and-witness SHA-256 marker is written atomically; later launches with the identical inputs skip discovery and restart the independent verification. A timeout during verification requires verification to restart (no internal verifier checkpoint). The two earlier boundary verifiers run after the independent complement verifier passes. All must pass before the final computational status is set. An independent verifier disagreement is NOT a certificate; preserve evidence and request an audit.

## Output and exit codes

`results/state.txt` records the last batch stage. The stack writes `drksresearch_*.log` and `drksresearch_*.status.json` in the project root; those are authoritative for a forced timeout or container failure. In particular, a state of `DISCOVERY_RUNNING` or `VERIFICATION_RUNNING` following exit 124 does not imply that a process is still running. Project logs have timestamps and do not overwrite historical runs. Exit 0 means the three computational checks passed, still subject to mathematical audit; 2 means inconclusive (iteration/soft limit, stalled discovery, or independent verifier feasibility); 124 is the stack's hard timeout. Other nonzero codes indicate execution failure. The final state `COMPUTATIONAL_CHECKS_PASSED` is not asserted for this package's seed.

Expected final messages:

```
PASS: complement of all certified neighborhoods excluded in reduced quadrant.
PASS: Class III excluded at radius 218240/1000000.
PASS: side rectangle excluded at radius 218240/1000000.
```

Return the complete `results/` directory, the latest supervisor `.log` and `.status.json`, and any changed source files. Prefer a ZIP of those items. Preserve the original project folder for resume. Do not delete an inconclusive checkpoint.

## Changes from the original handoff

- Root `run_batch.sh` honors the DRKS interface. Uses the active Python venv, relative paths, pipefail, and distinct inconclusive exit codes. No pip or host ownership operations inside the batch. No Gurobi is installed so WLS preflight is not applicable.
- Candidate coverage evaluation is parallelized across fixed-size chunks; dominance reduction is distributed by group. Candidate generation and combinatorial search remain serial. Workers inherit read-only inputs on Linux via explicit `fork`. No nested BLAS parallelism. The independent verifier retains its separate pure-integer implementation and now distributes candidate chunks too; it does not import discovery.
- Mathematical radius, profiles, checkpoint, conservative rounding rules, and search logic are unchanged. Discovery remains exploratory; only independent exact infeasibility suffices. Original evidence logs are preserved as historical artifacts. The original proof notes still describe the same mathematical approach.
- Tested with Python 3.13.5 / NumPy 2.3.5 in the available Linux environment, not the user's Python 3.14 Docker image. Both discovery and verifier reproduced the 621-point mask counts and 82-node feasible result. Discovery enumeration: 5.54 s (one worker), 3.72 s (eight workers), single measurements on this environment; not a host benchmark. Large runs and successful complement certificates remain untested.
- Batch smoke test: one iteration with 8 workers returned exit 2 and atomically saved 629 points; a second invocation resumed from 629 and saved 637 points, again returning exit 2. These smoke-test logs and the resulting optional witness are in `evidence/`. The shipped default is still the original 621-point seed to preserve the baseline. To use the smoke-test witness instead, create `results/` and copy `evidence/smoke_resume_witness_637.txt` to `results/witness.txt` before launch.
