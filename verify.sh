#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
if [[ "${BASE_ONLY:-0}" != 0 ]]; then echo "Unset BASE_ONLY to run the complete verification.";exit 1;fi
export PYTHONDONTWRITEBYTECODE=1
python3 audit_identities.py
bash verify_initial.sh
bash verify_aux.sh
bash verify_splits.sh
echo "All checks passed."
