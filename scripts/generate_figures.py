#!/usr/bin/env python3
"""Generate publication-grade 3-panel Figure 1 for Mission #3."""
from __future__ import annotations

import math
from pathlib import Path
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np


def primitive_root(p: int) -> int:
    for g in range(2, p):
        if len({pow(g, k, p) for k in range(p - 1)}) == p - 1:
            return g
    raise RuntimeError(p)


def main() -> int:
    out_dir = Path(__file__).resolve().parent.parent / "paper" / "figures"
    out_dir.mkdir(parents=True, exist_ok=True)

    plt.rcParams.update({
        "font.family": "serif",
        "font.size": 9.3,
        "axes.titlesize": 10.2,
        "axes.labelsize": 9.3,
        "legend.fontsize": 7.8,
        "xtick.labelsize": 8.3,
        "ytick.labelsize": 8.3,
        "axes.linewidth": 0.9,
        "grid.alpha": 0.25,
    })

    fig, axes = plt.subplots(1, 3, figsize=(13.6, 4.15), dpi=300)
    fig.subplots_adjust(left=0.055, right=0.985, top=0.86, bottom=0.16, wspace=0.28)

    # Panel (a): Galois-Rayleigh Sub-Multiplicity Bound vs Bare Multiplicity on C_6 (1/sqrt(5))
    ax = axes[0]
    ds = np.arange(3, 19)
    mult_cap = np.array([6 if d == 3 else 2 * d - 1 for d in ds], dtype=float)  # exact CS/mult cap (6 at d=3, 2d-1 for d>=4)
    mu5 = 1.0 + math.sqrt(5.0)
    ray_caps = []
    for d in ds:
        cap = None
        for N0 in range(d + 1, 2 * d + 5):
            ell = N0 - d
            r = N0 - 2 * ell
            if r < 0:
                cap = N0 - 1
                break
            S1 = N0 - 2 * ell
            S2 = N0 * N0 - 12 * ell
            if r == 0:
                if not (S1 == 0 and S2 == 0):
                    cap = N0 - 1
                    break
            else:
                F = r * S2 - S1 * S1
                E = r * (r - 1) * mu5 * mu5 - 2 * (r - 1) * S1 * mu5 + S1 * S1 - S2
                if F < 0 or (r * mu5 - S1) < -1e-9 or E < -1e-9:
                    cap = N0 - 1
                    break
        ray_caps.append(cap)
    ray_caps = np.array(ray_caps, dtype=float)
    jtyzz_base = ds.astype(float)  # JTYZZ k(lambda) = infty => d + o(d)

    ax.plot(ds, mult_cap, "s--", color="#7f8c8d", ms=4.0, lw=1.3, label=r"Multiplicity / CS bound ($6$ at $d{=}3$; $2d{-}1$)")
    ax.plot(ds, ray_caps, "o-", color="#c0392b", ms=4.8, lw=1.6, label=r"Rayleigh cone $E_{\mu}\geq 0$ ($\approx 1.382\,d$)")
    ax.plot(ds, jtyzz_base, "^:", color="#1f77b4", ms=4.0, lw=1.2, label=r"JTYZZ asymp. $d+o(d)$ ($k=\infty$)")
    ax.fill_between(ds, ray_caps, mult_cap, color="#f5b7b1", alpha=0.28)
    ax.annotate(r"Exact $N_{1/\sqrt{5}}(4)=6$" + "\n" + r"($E=-12$, $F=+12$)",
                xy=(4, 6), xytext=(5.6, 22.0),
                fontsize=7.8, color="#922b21", fontweight="bold",
                bbox=dict(boxstyle="round,pad=0.25", fc="#fdedec", ec="#c0392b", lw=0.75),
                arrowprops=dict(arrowstyle="->", color="#922b21", lw=0.9))
    ax.set_title(r"(a) Galois–Rayleigh Sandwich on $\alpha=1/\sqrt{5}$", fontweight="bold", pad=8)
    ax.set_xlabel(r"Dimension $d$")
    ax.set_ylabel(r"Upper bound on $N_{1/\sqrt{5}}(d)$")
    ax.set_xlim(2.5, 18.5)
    ax.set_ylim(0, 38)
    ax.grid(True)
    ax.legend(loc="upper left", frameon=True, framealpha=0.92)

    # Panel (b): Hadamard Multi-Rank Schur Borders Shattering the Schur-Limited Phase
    ax = axes[1]
    specs = [
        (r"$(4,17)$", 4, 17, 4),
        (r"$(4,41)$", 4, 41, 4),
        (r"$(4,97)$", 4, 97, 4),
        (r"$(4,193)$", 4, 193, 4),
        (r"$(6,37)$", 6, 37, 8),
        (r"$(6,73)$", 6, 73, 8),
        (r"$(8,17)$", 8, 17, 8),
        (r"$(8,97)$", 8, 97, 8),
    ]
    r1_vals, hr_vals, lbls = [], [], []
    for lbl, m, p, h in specs:
        g = primitive_root(p)
        k = (p - 1) // m
        s = m // 2
        cosets = [{pow(g, m * j + c, p) for j in range(k)} for c in range(m)]
        D = set()
        for c in range(s):
            D |= cosets[c]
        eigs = [2.0 + 2.0 * sum(math.cos(2.0 * math.pi * (pow(g, j, p) * a % p) / p) for a in D) for j in range(m)]
        mu = max(eigs)
        gal = math.sqrt((k + 1) * m * (p + 1)) - p
        r1_vals.append((mu * mu / (p - mu)) / gal)
        hr_vals.append(((h - 1) * mu * mu / p) / gal)
        lbls.append(lbl)

    x = np.arange(len(lbls))
    w = 0.36
    ax.bar(x - w / 2, r1_vals, width=w, color="#e67e22", edgecolor="#1c2833", lw=0.7, label="Rank-1 border ($r=1$)")
    ax.bar(x + w / 2, hr_vals, width=w, color="#1f77b4", edgecolor="#1c2833", lw=0.7, label=r"Hadamard ($r=h-1$, $h\in\{4,8\}$)")
    ax.axhline(1.0, color="#c0392b", linestyle="--", lw=1.2, label=r"Galois threshold ($1.0\times$)")
    for i, (v1, vh) in enumerate(zip(r1_vals, hr_vals)):
        if v1 < 1.0:
            ax.text(i - w / 2, v1 - 0.14, f"{v1:.2f}x", ha="center", va="top", fontsize=5.8, color="#ffffff", fontweight="bold")
        ax.text(i + w / 2, vh + 0.14, f"{vh:.1f}x", ha="center", va="bottom", fontsize=6.8, color="#154360", fontweight="bold")
    ax.set_title(r"(b) Hadamard Borders Close Schur-Limited Phase", fontweight="bold", pad=8)
    ax.set_xlabel(r"Gauss-period family $(m, p)$")
    ax.set_ylabel(r"Slope ratio $\mathrm{slope}_{\mathrm{Schur}} / \mathrm{slope}_{\mathrm{Gal}}$")
    ax.set_xticks(x)
    ax.set_xticklabels(lbls, fontsize=7.6)
    ax.set_ylim(0, 8.2)
    ax.grid(True, axis="y")
    ax.legend(loc="upper left", frameon=True, framealpha=0.92)

    # Panel (c): Non-Cyclic Kronecker-Weber Tensor Trace Margins ((k+1)*T2 / n^2 > 1)
    ax = axes[2]
    t_specs = [
        (r"$C_6{\otimes}C_{14}$" + "\n" + r"$(\mathbb{Z}/2)^2$", (22 * 336) / (84 * 84), "#27ae60"),
        (r"$C_6{\otimes}C_{18}$" + "\n" + r"$(\mathbb{Z}/2)^2$", (28 * 432) / (108 * 108), "#27ae60"),
        (r"$C_{6,14,18}$" + "\n" + r"$(\mathbb{Z}/2)^3$", (190 * 12096) / (1512 * 1512), "#1e8449"),
        (r"$D_5{\otimes}D_7$" + "\n" + r"$\mathbb{Z}/2{\times}\mathbb{Z}/3$", (5 * 288) / (35 * 35), "#2980b9"),
        (r"$D_7{\otimes}D_{11}$" + "\n" + r"$\mathbb{Z}/3{\times}\mathbb{Z}/5$", (5 * 1440) / (77 * 77), "#2980b9"),
        (r"$D_{5,7,11}$" + "\n" + r"$m{=}30$", (9 * 17280) / (385 * 385), "#8e44ad"),
        (r"$D_{7,11,13,17}$" + "\n" + r"$m{=}720$", (17 * 17418240) / (17017 * 17017), "#8e44ad"),
    ]
    xl = np.arange(len(t_specs))
    vals_c = [s[1] for s in t_specs]
    cols_c = [s[2] for s in t_specs]
    ax.bar(xl, vals_c, width=0.60, color=cols_c, edgecolor="#1c2833", lw=0.7)
    ax.axhline(1.0, color="#c0392b", linestyle="--", lw=1.2, label=r"Sharpness threshold $\ell T_2 / n^2 = 1$")
    for i, val in enumerate(vals_c):
        ax.text(i, val + 0.012, f"{val:.3f}", ha="center", va="bottom", fontsize=7.0, fontweight="bold")
    ax.set_title(r"(c) Non-Cyclic Abelian Tensor Margin $\ell T_2 / n^2$", fontweight="bold", pad=8)
    ax.set_xlabel(r"Kronecker–Weber tensor family & $\mathrm{Gal}(K/\mathbb{Q})$")
    ax.set_ylabel(r"Trace-obstruction ratio $(k+1)T_2 / n^2$")
    ax.set_xticks(xl)
    ax.set_xticklabels([s[0] for s in t_specs], fontsize=6.4)
    ax.set_ylim(0.95, 1.30)
    ax.grid(True, axis="y")
    ax.legend(loc="upper right", frameon=True, framealpha=0.92)

    pdf_path = out_dir / "fig1_hadamard_rayleigh.pdf"
    png_path = out_dir / "fig1_hadamard_rayleigh.png"
    fig.savefig(pdf_path)
    fig.savefig(png_path, dpi=300)
    plt.close(fig)
    print(f"Saved {pdf_path} ({pdf_path.stat().st_size} bytes)")
    print(f"Saved {png_path} ({png_path.stat().st_size} bytes)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
