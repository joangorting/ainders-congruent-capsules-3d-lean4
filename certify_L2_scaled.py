import os
from fractions import Fraction
from exact_q_certify_dk13 import certify_congruent_capsule

CERT_DIR = os.path.join(os.path.dirname(os.path.abspath(__file__)), "certs")

L2_SUITE = [
    ("cert_a1_10_L2D5.json", Fraction(1, 10), 2, 5, Fraction(3, 2), 1e-3,   44),
    ("cert_a1_4_L2D5.json",  Fraction(1, 4),  2, 5, Fraction(3, 2), 1e-3,   44),
    ("cert_a1_2_L2D5.json",  Fraction(1, 2),  2, 5, Fraction(3, 2), 1e-3,   44),
    ("cert_a3_4_L2D5.json",  Fraction(3, 4),  2, 5, Fraction(3, 2), 1e-3,   40),
    ("cert_a1_L2D5.json",    Fraction(1, 1),  2, 5, Fraction(3, 2), 1.8e-4, 46),
]

if __name__ == "__main__":
    import sys
    only = set(sys.argv[1:])
    for fname, alpha_q, L, D, ra_q, backoff, den_bits in L2_SUITE:
        if only and fname not in only:
            continue
        ok, msg, _ = certify_congruent_capsule(
            alpha_q, L=L, D=D, r_a_q=ra_q, backoff=backoff, den_bits=den_bits,
            save_path=os.path.join(CERT_DIR, fname),
        )
        print(f"RESULT {fname}: ok={ok} | {msg}", flush=True)
