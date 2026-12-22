"""Floating-point checks of the identities, constants and examples of the paper.

Writes weak_gamma_young_and_coloured_riesz_verification.json next to this file.  Needs numpy.  The checks
illustrate the statements and are not part of any proof.
"""
import json
import math
from pathlib import Path

import numpy as np

rng = np.random.default_rng(20261222)
out = {}


# --- the convolution inequality with a weak norm of the kernel -------------------------------------
def level_const(p1, P):
    return (1 - 1 / p1) / 4 * (4 * P / p1) ** (-P * (1 - 1 / p1))


def young_const(p1, p2, P):
    return (p2 / (p2 - 1) / 2 * level_const(p1, P) ** (-p2)) ** (1 / P)


def weak_norm(F, p):
    s = np.sort(F.ravel())[::-1]
    return float(np.max(s * np.arange(1, s.size + 1) ** (1 / p)))


def cyclic(F, V):
    return np.maximum(np.real(np.fft.ifft(np.fft.fft(F) * np.fft.fft(V))), 0)


worst, trials = 0.0, 0
for _ in range(3000):
    p1, p2 = 1 + rng.uniform(0.05, 4), 1 + rng.uniform(0.05, 4)
    inv = 1 / p1 + 1 / p2 - 1
    if inv <= 0.02:
        continue
    P, n = 1 / inv, int(rng.integers(2, 400))
    x = np.minimum(np.arange(n), n - np.arange(n)) + 1.0
    F = x ** (-1 / p1) if rng.random() < 0.5 else rng.permutation(np.arange(1, n + 1) ** (-1 / p1))
    V = x ** (-rng.uniform(0, 2)) if rng.random() < 0.5 else rng.exponential(size=n) ** 3
    lhs = np.sum(cyclic(F, V) ** P) ** (1 / P)
    rhs = young_const(p1, p2, P) * weak_norm(F, p1) * np.sum(V ** p2) ** (1 / p2)
    worst, trials = max(worst, lhs / rhs), trials + 1
out["weak_young"] = {"trials": trials, "largest_ratio_lhs_rhs": worst, "holds": worst <= 1}

# the relation of exponents forces p2 < P if and only if p1 > 1
bad = 0
for _ in range(20000):
    p1, p2 = rng.uniform(0.3, 6), rng.uniform(1.01, 6)
    inv = 1 / p1 + 1 / p2 - 1
    if inv > 1e-9 and abs(p1 - 1) > 1e-9:
        bad += (p2 < 1 / inv) != (p1 > 1)
out["p2_less_than_P_iff_p1_greater_than_1"] = {"violations": int(bad)}

# --- the heat kernel ------------------------------------------------------------------------------
heat = []
for d in (1, 2, 3):
    ball = math.pi ** (d / 2) / math.gamma(d / 2 + 1)
    K = (ball * (d / (2 * math.pi)) ** (d / 2) / (4 * math.pi)) ** (d / (d + 2))
    for sigma in (0.01, 1.0, 50.0):
        tmax = sigma ** (-2 / d) / (4 * math.pi)
        edges = np.linspace(0, 1, 400001) * tmax
        t = (edges[1:] + edges[:-1]) / 2
        r2 = np.maximum(-4 * t * np.log(sigma * (4 * math.pi * t) ** (d / 2)), 0)
        meas = ball * np.sum(r2 ** (d / 2)) * (tmax / 400000)
        heat.append({"d": d, "level": sigma, "sigma_times_measure_power": sigma * meas ** (d / (d + 2)),
                     "constant": K, "holds": bool(sigma * meas ** (d / (d + 2)) <= K)})
out["heat_kernel_weak_norm"] = {"cases": heat, "holds": all(c["holds"] for c in heat)}

viol = 0
for d in range(1, 7):
    for h in np.linspace(1.01, 5, 400):
        P = (d + 2) * (h - 1) / 2
        viol += abs(1 / P + 1 - d / (d + 2) - h / P) > 1e-12
        viol += (P > h) != (h > 1 + 2 / d)
out["critical_exponent"] = {"violations": int(viol)}


# --- the weighted Hausdorff-Young inequality and coloured square functions --------------------------
def orthonormal(n, m, kind):
    """Rows: orthonormal functions on n points of mass 1/n."""
    if kind == "trig":
        x = np.arange(n) / n
        rows = [np.ones(n)]
        for k in range(1, m):
            rows.append(math.sqrt(2) * (np.cos if k % 2 else np.sin)(2 * math.pi * ((k + 1) // 2) * x))
        return np.array(rows[:m])
    if kind == "haar":
        rows, size = [np.ones(n)], n
        while size > 1:
            for a in range(0, n, size):
                f = np.zeros(n)
                f[a:a + size // 2], f[a + size // 2:a + size] = 1, -1
                rows.append(f * math.sqrt(n / size))
            size //= 2
        return np.array(rows[:m])
    q, _ = np.linalg.qr(rng.normal(size=(n, m)))
    return q.T * math.sqrt(n)


hy, col = -math.inf, 0.0
for _ in range(1500):
    n = 2 ** int(rng.integers(2, 8))
    m = int(rng.integers(1, n // 2 + 1))
    f = orthonormal(n, m, ("trig", "haar", "random")[int(rng.integers(3))])
    w = np.max(np.abs(f), axis=1)
    k = rng.normal(size=n) * rng.exponential(size=n) ** 2
    if rng.random() < 0.3:
        k = np.zeros(n)
        k[int(rng.integers(n))] = 1
    zeta = 2 + rng.uniform(0.05, 8)
    p, pp = 2 * zeta / (zeta + 2), 2 * zeta / (zeta - 2)
    j = np.mean(np.abs(k) ** p)
    a = f @ k / n
    lhs = np.log(np.sum(w ** 2 * (np.abs(a) / w) ** pp) + 1e-300)
    hy = max(hy, lhs - (pp * math.log(2) + math.log(pp / (pp - 2)) + (pp - 1) * math.log(j)))
    mu = rng.exponential(size=m)
    M = np.sum(mu ** zeta * w ** 2) ** (1 / zeta)
    const = (2 ** pp * zeta / 2) ** ((zeta - 2) / zeta)
    col = max(col, np.sum((mu * a) ** 2) / (const * M ** 2 * j ** (2 / p)))
out["weighted_hausdorff_young"] = {"largest_log_ratio": hy, "holds": hy <= 0}
out["coloured_square_function"] = {"largest_ratio": col, "holds": col <= 1}

# exponents of the coloured estimate for the kernel |x|^(sigma-d)
viol = 0
for _ in range(20000):
    d, zeta, sd = int(rng.integers(1, 6)), 2 + rng.uniform(0.01, 20), rng.uniform(0.01, 0.99)
    eta = rng.uniform(0.3, 12)
    invq = 1 / eta + 0.5 - 1 / zeta - sd
    if invq <= 0 or 1 / invq <= eta or 1 / eta - 1 / zeta >= 0.5:
        continue
    r, p = 1 / (1 - sd), 2 * zeta / (zeta + 2)
    viol += not (p < r and p < eta and abs(invq + 0.5 + 1 / zeta - 1 / r - 1 / eta) < 1e-12)
out["coloured_exponents"] = {"violations": int(viol)}


# --- concentrated functions: the weights cannot be omitted ------------------------------------------
def riesz_ratio(R, r, eta, q, weight_power):
    """One normalised indicator of (-R, R), kernel |x|^(-1/r) on the line, norm over (-R, R)."""
    x = np.linspace(-R, R, 2001)
    a = 1 - 1 / r
    val = (2 * R) ** -0.5 * ((R - x) ** a + (R + x) ** a) / a
    lhs = np.mean(val ** q) ** (1 / q) * (2 * R) ** (1 / q)
    return lhs / ((2 * R) ** (-0.5 * weight_power) * (2 * R) ** (1 / eta))


zeta, r, eta = 4.0, 2.0, 2.5
q = 1 / (1 / r + 1 / eta - 0.5 - 1 / zeta)
out["concentration"] = {
    "zeta": zeta, "r": r, "eta": eta, "q": q,
    "radii": [1.0, 1e-2, 1e-4, 1e-6],
    "with_weights": [float(riesz_ratio(R, r, eta, q, 2 / zeta)) for R in (1.0, 1e-2, 1e-4, 1e-6)],
    "without_weights": [float(riesz_ratio(R, r, eta, q, 0)) for R in (1.0, 1e-2, 1e-4, 1e-6)],
}


# --- the negative part along the Euler scheme -------------------------------------------------------
def negative_part_bound(n, L, B, kappa, kappa4, T, delta, start):
    """Right-hand side of the theorem for nonnegative initial data with E|X_0|^2 = start."""
    alpha, beta = 2 * L * n + L ** 2 * kappa, 1 + 2 * B + kappa * B
    c = B + 2 * n ** 2 * L ** 2 + L ** 4 * kappa4 / 2
    return math.exp((alpha + beta) * T) * T * delta * c * (start + 1)


def euler(N, T, x0, cubic, paths=40000):
    n = x0.size
    delta = T / N
    A = np.zeros((n, n))
    for i in range(n - 1):
        A[i, i + 1] = A[i + 1, i] = 1.0
    c = np.array([[1.0, 0.5, 0.2, 0.0], [0.0, 1.0, 0.5, 0.2]])
    X = np.tile(x0, (paths, 1))
    for _ in range(N):
        lap = X @ A - X * A.sum(axis=1)
        z = math.sqrt(delta) * rng.normal(size=(paths, 2)) @ c
        X = X + delta * (lap - np.clip(X, -cubic, cubic)) + 2 * X * z
    return float(np.mean(np.sum(np.maximum(-X, 0) ** 2, axis=1))), float(np.mean(X.min(axis=1) < 0))


# path graph with 4 vertices and weights 1, f(u) = -clip(u, -2, 2), g(u) = 2u: the Lipschitz constant in the
# sum norm is L = 3, |b(x)| <= 5 |x| gives B = 25, and the largest variance of the noise is 1.25 delta
rows = []
for N in (6, 12, 24, 48):
    ms, pr = euler(N, 1.0, np.array([1.0, 0.0, 0.0, 0.5]), 2.0)
    bound = negative_part_bound(4, 3.0, 25.0, 1.25, 3 * 1.25 ** 2, 1.0, 1.0 / N, 1.25)
    rows.append({"steps": N, "step_condition": 3.0 / N <= 0.5, "below_bound": ms <= bound,
                 "mean_square_negative_part": ms, "divided_by_step": ms * N,
                 "fraction_of_paths_negative_at_T": pr})
# X_{j+1} = X_j (1 + xi_j) with xi = -2, 2 with probability delta^2 each and xi = +-sqrt(delta) otherwise:
# exact recursion for the second moments on {X > 0} and {X < 0}
order = []
for N in (10, 100, 1000, 10000):
    delta = 1.0 / N
    p, a, b = delta ** 2, 1.0, 0.0
    keep = (1 - 2 * p) * (1 + delta) + 9 * p
    for _ in range(N):
        a, b = keep * a + p * b, keep * b + p * a
    order.append({"steps": N, "below_bound": b <= negative_part_bound(1, 1.0, 1.0, 5.0, 33.0, 1.0, delta, 1.0),
                  "mean_square_negative_part_divided_by_step": b * N})
out["order_of_the_bound"] = {"cases": order,
                             "below_bound": all(c["below_bound"] for c in order),
                             "at_least_one": all(c["mean_square_negative_part_divided_by_step"] >= 1 for c in order)}
out["euler_negative_part"] = {"cases": rows,
                              "step_condition": all(c["step_condition"] for c in rows),
                              "below_bound": all(c["below_bound"] for c in rows),
                              "decreasing": all(a["mean_square_negative_part"] >= b["mean_square_negative_part"]
                                                for a, b in zip(rows, rows[1:]))}

# --- the sign of the pairing with the negative part -------------------------------------------------
low, neg = np.inf, 0
for _ in range(5000):
    n = int(rng.integers(2, 8))
    a = rng.exponential(size=(n, n))
    a = a + a.T
    u = rng.normal(size=n)
    low = min(low, float(np.sum((a @ u - a.sum(axis=1) * u) * np.maximum(-u, 0))))
u = np.array([-1.0, 0.0])
out["pairing_with_negative_part"] = {"minimum_over_random_graphs": low, "nonnegative": low >= -1e-12,
                                     "value_for_u_equal_(-1,0)": float((u[1] - u[0]) * 1.0)}

out["all_checks_hold"] = bool(
    out["weak_young"]["holds"] and out["heat_kernel_weak_norm"]["holds"]
    and out["weighted_hausdorff_young"]["holds"] and out["coloured_square_function"]["holds"]
    and out["p2_less_than_P_iff_p1_greater_than_1"]["violations"] == 0
    and out["critical_exponent"]["violations"] == 0 and out["coloured_exponents"]["violations"] == 0
    and out["euler_negative_part"]["step_condition"] and out["euler_negative_part"]["below_bound"]
    and out["euler_negative_part"]["decreasing"] and out["order_of_the_bound"]["below_bound"]
    and out["order_of_the_bound"]["at_least_one"]
    and out["pairing_with_negative_part"]["nonnegative"])
text = json.dumps(out, indent=1, default=lambda v: v.item())
Path(__file__).with_name("weak_gamma_young_and_coloured_riesz_verification.json").write_text(text + "\n")
print(text)
