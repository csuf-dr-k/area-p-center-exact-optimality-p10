"""CPU allocation from DRKS launcher, with conservative local fallback."""
import os
from pathlib import Path


def workers():
    raw = os.environ.get('CPU_CORES', '')
    if raw:
        if not raw.isdecimal() or int(raw) < 1:
            raise ValueError('CPU_CORES must be a positive integer')
        return int(raw)
    try:
        quota, period = Path('/sys/fs/cgroup/cpu.max').read_text().split()
        if quota != 'max':
            return max(1, int(quota)//int(period))
    except (OSError, ValueError):
        pass
    return max(1, min(8, os.process_cpu_count() if hasattr(os, 'process_cpu_count') else (os.cpu_count() or 1)))
