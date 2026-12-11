"""Fetch genuine public Netlib / HiGHS check MPS & QPS instances into bench/datasets/netlib/."""
import os
import urllib.request
import urllib.error

OUT_DIR = os.path.join(os.path.dirname(os.path.abspath(__file__)), "datasets", "netlib")
os.makedirs(OUT_DIR, exist_ok=True)

BASE = "https://raw.githubusercontent.com/ERGO-Code/HiGHS/master/check/instances"
INSTANCES = [
    "afiro.mps",
    "adlittle.mps",
    "avgas.mps",
    "blend.mps",
    "e226.mps",
    "shell.mps",
    "stair.mps",
    "25fv47.mps",
    "qptestnw.qps",
    "flugpl.mps",
    "egout.mps",
    "lseu.mps",
]

ok = []
for name in INSTANCES:
    dst = os.path.join(OUT_DIR, name)
    url = f"{BASE}/{name}"
    try:
        with urllib.request.urlopen(url, timeout=20) as resp:
            data = resp.read()
        with open(dst, "wb") as f:
            f.write(data)
        ok.append((name, len(data)))
        print(f"  [OK] {name:16s} ({len(data):7d} bytes)")
    except Exception as e:
        print(f"  [--] {name:16s} skipped ({e})")

print(f"Downloaded {len(ok)}/{len(INSTANCES)} genuine HiGHS/Netlib instances into {OUT_DIR}")
