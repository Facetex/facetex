"""Download official GNU GLPK 5.0 source tarball (4 MB) to build exact GMP `glpsol --exact` baseline."""
import os
import urllib.request

BASE_DIR = os.path.join(os.path.dirname(os.path.abspath(__file__)), "baselines")
os.makedirs(BASE_DIR, exist_ok=True)
TGZ_PATH = os.path.join(BASE_DIR, "glpk-5.0.tar.gz")
URL = "https://ftp.gnu.org/gnu/glpk/glpk-5.0.tar.gz"

print(f"Downloading {URL} ...")
with urllib.request.urlopen(URL, timeout=60) as resp:
    data = resp.read()
with open(TGZ_PATH, "wb") as f:
    f.write(data)
print(f"Saved {TGZ_PATH} ({len(data)} bytes)")
