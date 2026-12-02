#!/usr/bin/env python3
"""
verify_pub4_rc1_kit.py -- Pure-stdlib, zero-float, zero-numpy verifier for Publication #4 Private RC1.
Compatible with Python 3.9+ under `python3 -B -I -W error`.

Checks:
  1. finite.py, finite_b.py, and pure-stdlib chaincheck.py exit 0 and match Joan's reference logs bit-for-bit.
  2. Negative tamper control: corrupting one condition in conaa.txt causes chaincheck.py to exit non-zero (bad=1).
  3. prove_K_cleanroom.c compiles with `clang -O3 -Wall -Wextra -Werror` and passes m=2 (1 hit),
     m=3 (3,104 hits), and m=4 --relax1 (34/35 near-miss A_4=30).
  4. If ../crr/crr.log is complete, verifies exact binary-tree identity 2*(certified + outside) - nodes == 2^20,
     starting cells done exactly once == 1,048,576, 0 failures, 0 volume errors, 0 bad workers.
"""
import hashlib
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time


def run_checked(cmd, cwd=None):
    return subprocess.run(cmd, cwd=cwd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, universal_newlines=True)


def main():
    t0 = time.time()
    kit_dir = os.path.dirname(os.path.abspath(__file__))
    rc_dir = os.path.dirname(kit_dir)

    # 1. Run finite.py, finite_b.py, chaincheck.py under isolated -B -I -W error and diff against reference logs
    for name in ("finite", "finite_b", "chaincheck"):
        r = run_checked([sys.executable, "-B", "-I", "-W", "error", f"{name}.py"], cwd=kit_dir)
        assert r.returncode == 0, f"{name}.py failed ({r.returncode}): {r.stderr}"
        assert r.stderr == "", f"{name}.py emitted stderr: {r.stderr}"
        with open(os.path.join(kit_dir, f"ref_{name}.log")) as f:
            ref = f.read()
        assert r.stdout == ref, f"{name}.py output mismatch!\nGOT:\n{r.stdout}\nREF:\n{ref}"
    print("[PASS 1/4] finite.py, finite_b.py, chaincheck.py (pure-stdlib, -B -I -W error): 3/3 bit-exact match")

    # 2. Negative tamper control on conaa.txt
    tmp = tempfile.mkdtemp(prefix="pub4_tamper_")
    try:
        shutil.copy(os.path.join(kit_dir, "chaincheck.py"), tmp)
        shutil.copy(os.path.join(kit_dir, "orba.txt"), tmp)
        with open(os.path.join(kit_dir, "conaa.txt")) as f:
            toks = f.read().split()
        # Chart 0 starts with count then triples (x, y, s). Flip y of the first condition to 0 (never in orbit of x=1).
        assert toks[1] == "1"
        toks[2] = "0"
        with open(os.path.join(tmp, "conaa.txt"), "w") as f:
            f.write(" ".join(toks) + "\n")
        rt = run_checked([sys.executable, "-B", "-I", "-W", "error", "chaincheck.py"], cwd=tmp)
        assert rt.returncode != 0, "Tamper control unexpectedly exited 0!"
        assert "not justified 1" in rt.stdout, f"Unexpected tamper stdout: {rt.stdout}"
    finally:
        shutil.rmtree(tmp, ignore_errors=True)
    print("[PASS 2/4] conaa.txt negative tamper control rejected (exit=1, not justified=1)")

    # 3. Compile prove_K_cleanroom.c cleanly and run positive + near-miss controls
    tmpk = tempfile.mkdtemp(prefix="pub4_k_")
    try:
        bin_path = os.path.join(tmpk, "prove_K_cleanroom")
        c_path = os.path.join(rc_dir, "prove_K_cleanroom.c")
        rc = run_checked(["clang", "-O3", "-Wall", "-Wextra", "-Werror", c_path, "-o", bin_path])
        assert rc.returncode == 0, f"clang failed: {rc.stderr}"
        r2 = run_checked([bin_path, "2"])
        assert r2.returncode == 0 and "hits=1, all_codeword_verified=1 (PASS)" in r2.stdout
        r3 = run_checked([bin_path, "3"])
        assert r3.returncode == 0 and "total_hits=3104, all_codeword_verified=3104 (PASS)" in r3.stdout
        r4r = run_checked([bin_path, "4", "--relax1"])
        assert r4r.returncode == 0 and "A_0..A_8=[1,0,0,0,30,720,4800,20880,39105]" in r4r.stdout and "hits=1" in r4r.stdout
    finally:
        shutil.rmtree(tmpk, ignore_errors=True)
    print("[PASS 3/4] prove_K_cleanroom.c compiled (-Wall -Wextra -Werror) & m=2/m=3/m=4 --relax1 controls PASS")

    # 4. Verify harvested crr.log, crr.out, and SHA_CRR.txt if present
    crr_dir = os.path.join(rc_dir, "crr")
    crr_log = os.path.join(crr_dir, "crr.log")
    if os.path.exists(crr_log):
        sha_crr = os.path.join(crr_dir, "SHA_CRR.txt")
        if os.path.exists(sha_crr):
            with open(sha_crr) as f:
                for line in f:
                    parts = line.split()
                    if len(parts) == 2:
                        expected_h, fname = parts
                        fpath = os.path.join(crr_dir, fname)
                        if os.path.exists(fpath):
                            with open(fpath, "rb") as bf:
                                got_h = hashlib.sha256(bf.read()).hexdigest()
                            assert got_h == expected_h, f"SHA_CRR mismatch on {fname}: {got_h} != {expected_h}"
        crr_out = os.path.join(crr_dir, "crr.out")
        if os.path.exists(crr_out):
            with open(crr_out) as f:
                assert f.read().strip() == "exit=0", "crr.out did not record exit=0"
        with open(crr_log) as f:
            txt = f.read()
        m = re.findall(
            r"t=(\d+) roots (\d+)/(\d+) nodes (\d+) certified (\d+) outside (\d+) fail (\d+) "
            r"volume errors (\d+) screen passes rejected (\d+) maxdepth (\d+) min \|N\| bound ([0-9.eE+-]+) bad workers (\d+)",
            txt,
        )
        assert m, "No progress lines in crr.log"
        t_s, roots, nroots, nodes, cert, out, fail, vol_err, rej, maxd, minb, badw = m[-1]
        roots_i, nroots_i, nodes_i, cert_i, out_i = map(int, (roots, nroots, nodes, cert, out))
        fail_i, vol_i, badw_i = map(int, (fail, vol_err, badw))
        assert nroots_i == 1048576 and roots_i == 1048576, f"crr incomplete: {roots_i}/{nroots_i}"
        assert fail_i == 0 and vol_i == 0 and badw_i == 0, f"crr errors: fail={fail_i}, vol={vol_i}, badw={badw_i}"
        assert 2 * (cert_i + out_i) - nodes_i == 1048576, (
            f"Tree identity mismatch: 2*({cert_i}+{out_i})-{nodes_i} != 1048576"
        )
        assert "starting cells done exactly once: 1048576 of 1048576" in txt
        assert "RESULT: ALL CELLS CERTIFIED OR OUTSIDE (0 failures)" in txt
        print(
            f"[PASS 4/4] crr.log complete & verified: roots={roots_i}/{nroots_i}, nodes={nodes_i}, "
            f"certified={cert_i}, outside={out_i}, tree_id=1048576 EXACT, fail=0, vol_err=0, bad_workers=0, min|N|={minb}"
        )
    else:
        print("[SKIP 4/4] crr/crr.log not yet harvested")

    print(f"ALL PUB4 RC1 KIT CHECKS PASSED in {time.time() - t0:.2f}s (python {sys.version.split()[0]})")


if __name__ == "__main__":
    main()
