import os
os.environ["OPENBLAS_NUM_THREADS"] = "4"
os.environ["OMP_NUM_THREADS"] = "4"

from fractions import Fraction
from exact_q_certify_dk13 import certify_congruent_capsule

CERT_DIR = os.path.join(os.path.dirname(os.path.abspath(__file__)), "certs")
os.makedirs(CERT_DIR, exist_ok=True)

L1_SUITE = [
    ("cert_a1_10_L1D5.json", Fraction(1, 10), 1, 5, Fraction(5, 3), 5e-4, 40),
    ("cert_a1_5_L1D5.json",  Fraction(1, 5),  1, 5, Fraction(3, 2), 5e-4, 40),
    ("cert_a1_4_L1D5.json",  Fraction(1, 4),  1, 5, Fraction(3, 2), 5e-4, 40),
    ("cert_a1_2_L1D5.json",  Fraction(1, 2),  1, 5, Fraction(3, 2), 5e-4, 40),
]

if __name__ == "__main__":
    import sys
    only = set(sys.argv[1:])
    for fname, alpha_q, L, D, ra_q, backoff, den_bits in L1_SUITE:
        if only and fname not in only:
            continue
        ok, msg, _ = certify_congruent_capsule(
            alpha_q, L=L, D=D, r_a_q=ra_q, backoff=backoff, den_bits=den_bits,
            save_path=os.path.join(CERT_DIR, fname),
        )
        print(f"RESULT {fname}: ok={ok} | {msg}", flush=True)
