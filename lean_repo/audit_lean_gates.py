import glob, os, pathlib, re, subprocess, sys
os.chdir(pathlib.Path(__file__).resolve().parent)

def strip_comments(src: str) -> str:
    s = re.sub(r'/-.*?-/', '', src, flags=re.S)
    s = re.sub(r'--[^\n]*', '', s)
    return s

files = sorted(glob.glob("CongruentCapsules/*.lean")) + ["CongruentCapsules.lean", "Solution.lean"]
forbidden = [
    ("sorry", r'\bsorry\b'),
    ("admit", r'\badmit\b'),
    ("native_decide", r'\bnative_decide\b'),
    ("decide +native", r'\bdecide\s*\+native\b'),
    ("axiom", r'\baxiom\b'),
    ("unsafe", r'\bunsafe\b'),
    ("implemented_by", r'implemented_by'),
    ("extern", r'@\[extern'),
    ("debug.skipKernelTC", r'debug\.skipKernelTC'),
]

failed = False
for path in files:
    raw = open(path).read()
    clean = strip_comments(raw)
    for name, pat in forbidden:
        if re.search(pat, clean, flags=re.M):
            print(f"FAIL: forbidden token '{name}' found in {path}")
            failed = True
    if path == "Solution.lean" and re.search(r'\bimport\s+Challenge\b', clean):
        print("FAIL: Solution.lean imports Challenge!")
        failed = True

# Verify Challenge.lean vs CongruentCapsules/Defs.lean verbatim def matching
ch_clean = strip_comments(open("Challenge.lean").read())
df_clean = strip_comments(open("CongruentCapsules/Defs.lean").read())
for sym in ["abbrev E", "def KRot", "def CongruentPacking", "noncomputable def upperDensityCong", "noncomputable def deltaCong"]:
    m1 = re.search(rf'({re.escape(sym)}\b.*?)(?=\n(?:abbrev|def|noncomputable|theorem|end)\b)', ch_clean, flags=re.S)
    m2 = re.search(rf'({re.escape(sym)}\b.*?)(?=\n(?:abbrev|def|noncomputable|theorem|end)\b)', df_clean, flags=re.S)
    if not m1 or not m2:
        print(f"FAIL: symbol '{sym}' missing in Challenge or Defs")
        failed = True
    elif re.sub(r'\s+', ' ', m1.group(1).strip()) != re.sub(r'\s+', ' ', m2.group(1).strip()):
        print(f"FAIL: symbol '{sym}' differs between Challenge and Defs!")
        failed = True

# Verify all five theorem signatures match verbatim between Challenge.lean and CongruentCapsules/Main.lean
mn_clean = strip_comments(open("CongruentCapsules/Main.lean").read())
for thm in ["upper_bound_tenth", "upper_bound_quarter", "upper_bound_half", "upper_bound_three_quarters", "upper_bound_one"]:
    m1 = re.search(rf'(theorem\s+{thm}\b.*?):=', ch_clean, flags=re.S)
    m2 = re.search(rf'(theorem\s+{thm}\b.*?):=', mn_clean, flags=re.S)
    if not m1 or not m2:
        print(f"FAIL: theorem '{thm}' missing in Challenge or Main")
        failed = True
    elif re.sub(r'\s+', ' ', m1.group(1).strip()) != re.sub(r'\s+', ' ', m2.group(1).strip()):
        print(f"FAIL: theorem '{thm}' signature differs between Challenge and Main!")
        failed = True

# Verify live #print axioms output
try:
    out = subprocess.check_output(["lake", "env", "lean", "AxiomAudit.lean"], text=True, stderr=subprocess.STDOUT)
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    for thm in [
        "CongruentCapsules.deltaCong_le_of_cert",
        "CongruentCapsules.upper_bound_tenth",
        "CongruentCapsules.upper_bound_quarter",
        "CongruentCapsules.upper_bound_half",
        "CongruentCapsules.upper_bound_three_quarters",
        "CongruentCapsules.upper_bound_one",
    ]:
        m = re.search(rf"'{re.escape(thm)}' depends on axioms: \[([^\]]*)\]", out)
        if not m:
            print(f"FAIL: AxiomAudit missing '{thm}'")
            failed = True
        else:
            used = {x.strip() for x in m.group(1).split(",") if x.strip()}
            if not used.issubset(allowed):
                print(f"FAIL: '{thm}' uses non-standard axioms: {used - allowed}")
                failed = True
except Exception as e:
    print(f"FAIL: AxiomAudit execution error: {e}")
    failed = True

if failed:
    sys.exit(1)
print(f"STATIC_AND_AXIOM_LEAN_GATES=PASS ({len(files)} files checked, 0 sorry/admit/native_decide/custom-axioms/skipKernelTC, Challenge==Defs==Main verbatim, standard axioms only)")
