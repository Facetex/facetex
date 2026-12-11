"""Extract and compile official GNU GLPK 5.0 (`glpsol.exe` with GMP exact simplex `glp_exact`) using GCC 16."""
import glob
import os
import shutil
import subprocess
import tarfile
from concurrent.futures import ThreadPoolExecutor

BASE = os.path.join(os.path.dirname(os.path.abspath(__file__)), "baselines")
TGZ = os.path.join(BASE, "glpk-5.0.tar.gz")
SRC_ROOT = os.path.join(BASE, "glpk-5.0")
OBJ_DIR = os.path.join(BASE, "glpk-obj")
OUT_EXE = os.path.join(BASE, "glpsol_exact.exe")

# Clean up unused soplex-master / soplex-build to save disk
for stale in ("soplex-master", "soplex-build", "soplex_master.zip"):
    sp = os.path.join(BASE, stale)
    if os.path.isdir(sp):
        shutil.rmtree(sp, ignore_errors=True)
    elif os.path.isfile(sp):
        os.remove(sp)

if not os.path.isdir(SRC_ROOT):
    print("Extracting glpk-5.0.tar.gz ...")
    with tarfile.open(TGZ, "r:gz") as tf:
        tf.extractall(BASE)

os.makedirs(OBJ_DIR, exist_ok=True)

GCC = r"C:\msys64\mingw64\bin\gcc.exe"
SRC_DIR = os.path.join(SRC_ROOT, "src")
INC_DIRS = [
    SRC_DIR,
    os.path.join(SRC_DIR, "amd"),
    os.path.join(SRC_DIR, "api"),
    os.path.join(SRC_DIR, "bflib"),
    os.path.join(SRC_DIR, "colamd"),
    os.path.join(SRC_DIR, "draft"),
    os.path.join(SRC_DIR, "env"),
    os.path.join(SRC_DIR, "intopt"),
    os.path.join(SRC_DIR, "minisat"),
    os.path.join(SRC_DIR, "misc"),
    os.path.join(SRC_DIR, "mpl"),
    os.path.join(SRC_DIR, "npp"),
    os.path.join(SRC_DIR, "proxy"),
    os.path.join(SRC_DIR, "simplex"),
    os.path.join(SRC_DIR, "zlib"),
    r"C:\msys64\mingw64\include",
]

# Write minimal config.h for MinGW64 + GMP exact arithmetic!
cfg_h = os.path.join(SRC_DIR, "config.h")
with open(cfg_h, "w", encoding="utf-8") as f:
    f.write("#define HAVE_GMP 1\n")

c_files = sorted(
    cf for cf in glob.glob(os.path.join(SRC_DIR, "**", "*.c"), recursive=True)
    if not cf.replace("\\", "/").endswith("proxy/main.c")
)
# Keep all standard GLPK library sources + glpsol CLI frontend
c_files.append(os.path.join(SRC_ROOT, "examples", "glpsol.c"))
print(f"Compiling {len(c_files)} GLPK 5.0 C units with -O3 -DHAVE_GMP ...")

inc_flags = []
for d in INC_DIRS:
    inc_flags.extend(["-I", d])

def compile_one(cf):
    rel = os.path.relpath(cf, SRC_ROOT).replace("\\", "_").replace("/", "_")
    obj = os.path.join(OBJ_DIR, rel + ".o")
    if os.path.exists(obj):
        return obj
    cmd = [GCC, "-std=gnu11", "-O3", "-DHAVE_CONFIG_H", "-DHAVE_GMP", "-w", "-c", cf, "-o", obj] + inc_flags
    proc = subprocess.run(cmd, capture_output=True, text=True)
    if proc.returncode != 0:
        raise RuntimeError(f"Failed compiling {cf}:\n{proc.stderr}")
    return obj

with ThreadPoolExecutor(max_workers=8) as ex:
    objs = list(ex.map(compile_one, c_files))

print(f"Linking {OUT_EXE} against libgmp.a ...")
link_cmd = [GCC, "-O3", "-o", OUT_EXE] + objs + [r"C:\msys64\mingw64\lib\libgmp.a", "-static-libgcc", "-lm"]
proc = subprocess.run(link_cmd, capture_output=True, text=True)
if proc.returncode != 0:
    raise RuntimeError(f"Link failed:\n{proc.stderr}")

OUT_DLL = os.path.join(BASE, "libglpk_exact.dll")
lib_objs = [o for o in objs if not o.endswith("examples_glpsol.c.o")]
print(f"Linking {OUT_DLL} (in-process zero-spawn-overhead benchmark library) ...")
dll_cmd = [GCC, "-O3", "-shared", "-Wl,--export-all-symbols", "-o", OUT_DLL] + lib_objs + [r"C:\msys64\mingw64\lib\libgmp.a", "-static-libgcc", "-lm"]
proc_dll = subprocess.run(dll_cmd, capture_output=True, text=True)
if proc_dll.returncode != 0:
    raise RuntimeError(f"DLL Link failed:\n{proc_dll.stderr}")

# Quick smoke check on --version
ver = subprocess.run([OUT_EXE, "--version"], capture_output=True, text=True, check=True)
print("GLPK exact binary + DLL built successfully!\n" + ver.stdout.splitlines()[0])
