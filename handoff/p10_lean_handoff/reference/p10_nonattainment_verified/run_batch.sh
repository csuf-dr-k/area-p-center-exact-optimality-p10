#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"

# DRKS supervisor already installed requirements in its temporary venv.
# Avoid BLAS/OpenMP oversubscription: worker processes are the parallel unit.
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
export BLIS_NUM_THREADS=1 NUMEXPR_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
export PYTHONUNBUFFERED=1
unset PYTHONOPTIMIZE
ITERATIONS=${ITERATIONS:-1000}
BATCH=${BATCH:-8}
SOFT_SECONDS=${SOFT_SECONDS:-0}
mkdir -p results
stamp=$(date -u +%Y%m%dT%H%M%S_%NZ)
state() {
    printf '%s\n' "$1" > results/state.tmp
    mv -f results/state.tmp results/state.txt
}
trap 'rc=$?; printf "BATCH_EXIT=%s\n" "$rc"; exit "$rc"' EXIT
sha256sum -c SOURCE_SHA256.txt
python -c 'from cpu_config import workers; import numpy,sys; print("Python",sys.version,"NumPy",numpy.__version__,"CPU workers",workers())'
if [[ ! -f results/witness.txt ]]; then
    cp checkpoint_621.txt results/witness.tmp
    mv -f results/witness.tmp results/witness.txt
fi
# A prior discovery PASS is reusable ONLY for the same witness and sources.
# The verifier must still be executed; discovery is not independent evidence.
if [[ -f results/discovery_pass.sha256 ]] && sha256sum -c results/discovery_pass.sha256; then
    echo 'Resuming independent verification of unchanged discovery witness.'
else
    rm -f results/discovery_pass.sha256
    state DISCOVERY_RUNNING
    set +e
    python -u prove.py --witness results/witness.txt --output results/witness.txt \
        --iterations "$ITERATIONS" --batch "$BATCH" --soft-seconds "$SOFT_SECONDS" \
        2>&1 | tee "results/discovery_${stamp}.log"
    codes=("${PIPESTATUS[@]}")
    set -e
    if (( codes[1] != 0 )); then state LOGGING_ERROR; exit "${codes[1]}"; fi
    if (( codes[0] != 0 )); then
        if (( codes[0] == 2 )); then state NOT_CERTIFIED; else state DISCOVERY_ERROR; fi
        exit "${codes[0]}"
    fi
    sha256sum prove.py cpu_config.py results/witness.txt > results/discovery_pass.tmp
    mv -f results/discovery_pass.tmp results/discovery_pass.sha256
fi
state VERIFICATION_RUNNING
set +e
python -u verify.py results/witness.txt 2>&1 | tee "results/verification_${stamp}.log"
codes=("${PIPESTATUS[@]}")
set -e
if (( codes[1] != 0 )); then state LOGGING_ERROR; exit "${codes[1]}"; fi
if (( codes[0] != 0 )); then
    if (( codes[0] == 2 )); then
        state VERIFIER_DISAGREEMENT
        rm -f results/discovery_pass.sha256
    else state VERIFIER_ERROR; fi
    exit "${codes[0]}"
fi
state BOUNDARY_VERIFICATION_RUNNING
python -u previous_boundary_certificates/p10_classIII/verify_classIII.py 2>&1 | tee "results/boundary_III_${stamp}.log"
python -u previous_boundary_certificates/p10_classII/verify_classII.py 2>&1 | tee "results/boundary_II_${stamp}.log"
sha256sum prove.py verify.py cpu_config.py proof_notes.md run_batch.sh requirements.txt results/witness.txt previous_boundary_certificates/p10_classIII/{verify_classIII.py,witness.txt} previous_boundary_certificates/p10_classII/{verify_classII.py,witness.txt} > "results/sha256_${stamp}.txt"
state COMPUTATIONAL_CHECKS_PASSED
printf '%s\n' 'All three computational exclusion checks passed; retain the package for final mathematical audit.'
