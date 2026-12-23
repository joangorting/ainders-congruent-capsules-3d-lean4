import os, pathlib, subprocess, sys, tempfile

os.chdir(pathlib.Path(__file__).resolve().parent)

LEAN_TEST = r"""
import CongruentCapsules.CertVerify

namespace CongruentCapsules.TamperTest

-- Valid 2x2 PSD matrix W = [[5, 2], [2, 5]], R = [[2], [1, 2]] => R R^T = [[4, 2], [2, 5]], E = [[1, 0], [0, 0]] (DD!)
def W_ok : List (List SNat) := [[.p 5, .p 2], [.p 2, .p 5]]
def R_ok : List (List SNat) := [[.p 2], [.p 1, .p 2]]

-- Positive controls (2/2 must evaluate to true)
example : psdOK 1 1 W_ok R_ok = true := by decide +kernel
example : psdOK 4 1 [[.p 2, .p 1], [.p 1, .p 2]] [[.p 2], [.p 1, .p 2]] = true := by decide +kernel

-- 12 Negative controls (12/12 must evaluate to false in the kernel!)
-- 1. Zero S2
example : psdOK 0 1 W_ok R_ok = false := by decide +kernel
-- 2. Asymmetric W (upper != lower)
example : psdOK 1 1 [[.p 5, .p 2], [.p 1, .p 5]] R_ok = false := by decide +kernel
-- 3. Sign flip on off-diagonal breaking symmetry
example : psdOK 1 1 [[.p 5, .p 2], [.m 2, .p 5]] R_ok = false := by decide +kernel
-- 4. Non-PSD matrix (negative eigenvalue: [[1, 2], [2, 1]])
example : psdOK 1 1 [[.p 1, .p 2], [.p 2, .p 1]] [[.p 1], [.p 2, .p 1]] = false := by decide +kernel
-- 5. Negative diagonal entry
example : psdOK 1 1 [[.m 5, .p 0], [.p 0, .p 5]] [[.p 0], [.p 0, .p 2]] = false := by decide +kernel
-- 6. Off-diagonal residual exceeds diagonal margin (dd violation on row 0)
example : psdOK 1 1 [[.p 5, .p 4], [.p 4, .p 5]] R_ok = false := by decide +kernel
-- 7. Corrupted Cholesky factor R (wrong sign)
example : psdOK 1 1 W_ok [[.p 2], [.m 1, .p 2]] = false := by decide +kernel
-- 8. Corrupted two-sided scale C too large (makes residual negative)
example : psdOK 1 2 W_ok R_ok = false := by decide +kernel
-- 9. Non-square W (row 0 too short)
example : psdOK 1 1 [[.p 5], [.p 2, .p 5]] R_ok = false := by decide +kernel
-- 10. Non-square W (extra row)
example : psdOK 1 1 [[.p 5, .p 2], [.p 2, .p 5], [.p 0, .p 0]] R_ok = false := by decide +kernel
-- 11. Mismatched R row count
example : psdOK 1 1 W_ok [[.p 2]] = false := by decide +kernel
-- 12. 3x3 subtle symmetric violation in (1,2) vs (2,1)
example : psdOK 1 1
    [[.p 5, .p 1, .p 0], [.p 1, .p 5, .p 2], [.p 0, .p 1, .p 5]]
    [[.p 2], [.p 0, .p 2], [.p 0, .p 0, .p 2]] = false := by decide +kernel

end CongruentCapsules.TamperTest
"""

with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False) as tf:
    tf.write(LEAN_TEST)
    tmp_path = tf.name

try:
    p = subprocess.run(["lake", "env", "lean", tmp_path], capture_output=True, text=True)
    if p.stdout:
        print(p.stdout, end="")
    if p.stderr:
        print(p.stderr, end="", file=sys.stderr)
    if p.returncode != 0:
        print(f"LEAN_TAMPER_TESTS=FAIL (exit={p.returncode})")
        sys.exit(p.returncode)
    print("LEAN_TAMPER_TESTS=PASS (2/2 positive controls accepted, 12/12 negative controls rejected by kernel decide +kernel)")
finally:
    os.unlink(tmp_path)
