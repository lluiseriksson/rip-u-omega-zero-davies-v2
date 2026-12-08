"""Generate publication-grade vector PDF figures for ARR-2026-53WA9C4RB39JRRXF v2.

Figures produced:
  - figures/fig1_sech_and_boltzmann.pdf
      (a) Exact omega != 0 deviation ratio E_sigma^{(+-omega)} / E_naive^{(+-omega)} = sech(beta*omega/2)
          with exact rational witnesses (1/1 -> 1, 1/2 -> 4/5, 1/3 -> 3/5, 1/4 -> 8/17, 1/5 -> 5/13).
      (b) Boltzmann-commutator prefactor (1/2)(1 + exp(-beta|omega|/2))^2 attaining its strict
          global maximum 2 at omega = 0 and decaying monotonically toward 1/2.
  - figures/fig2_nonlinear_floor_and_directionality.pdf
      (a) Exact nonlinear two-level omega = 0 coherence-loss ratio r^{(0)}(rho) / (2*Gamma_0)
          vs normalized coherence |c| / sqrt(p(1-p)) across populations p in {0.5, 0.7, 0.85},
          strictly exceeding the universal MLSI floor 1 and approaching 1+ as |c| -> 0.
      (b) Exact qutrit REG+ directionality separation kappa_down / kappa_up = eta^2 across eta in [0, 1],
          highlighting eta = 1/32 (1/1024 < 10^-3) and the exact dark-coherence witness at eta = 0.
"""
from __future__ import annotations

import pathlib
import numpy as np
import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 9.5,
    "axes.titlesize": 10.0,
    "axes.labelsize": 9.5,
    "legend.fontsize": 8.5,
    "xtick.labelsize": 8.5,
    "ytick.labelsize": 8.5,
    "axes.linewidth": 0.8,
    "pdf.fonttype": 42,
    "ps.fonttype": 42,
})

OUT_DIR = pathlib.Path(__file__).resolve().parent.parent / "figures"
OUT_DIR.mkdir(parents=True, exist_ok=True)


def make_fig1() -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(9.2, 3.6), dpi=300)

    # Panel (a): sech(beta*omega/2) exact deviation law
    x = np.linspace(0.0, 4.0, 400)
    sech_vals = 1.0 / np.cosh(x / 2.0)
    ax1.plot(x, sech_vals, color="#1f4e79", lw=2.0, label=r"$\operatorname{sech}(\beta\omega/2)$ (exact)")
    ax1.axhline(1.0, color="#888888", ls="--", lw=0.9, label=r"Naive plain-commutator ratio $= 1$")

    witnesses = [
        (0.0, 1.0, r"$r=1\,(1)$", (0.14, 0.93)),
        (2.0 * np.log(2.0), 4.0 / 5.0, r"$r=1/2\,(4/5)$", (2.0 * np.log(2.0) + 0.14, 0.81)),
        (2.0 * np.log(3.0), 3.0 / 5.0, r"$r=1/3\,(3/5)$", (2.0 * np.log(3.0) + 0.14, 0.61)),
        (2.0 * np.log(4.0), 8.0 / 17.0, r"$r=1/4\,(8/17)$", (2.0 * np.log(4.0) + 0.12, 0.49)),
        (2.0 * np.log(5.0), 5.0 / 13.0, r"$r=1/5\,(5/13)$", (2.0 * np.log(5.0) - 0.95, 0.30)),
    ]
    wx = [w[0] for w in witnesses]
    wy = [w[1] for w in witnesses]
    ax1.scatter(wx, wy, color="#c0392b", s=28, zorder=5, label="Exact rational witnesses")
    for xw, yw, lbl, (tx, ty) in witnesses:
        ax1.annotate(lbl, xy=(xw, yw), xytext=(tx, ty), fontsize=7.8,
                     color="#222222", arrowprops=dict(arrowstyle="-", color="#777777", lw=0.6))

    ax1.set_title(r"(a) Exact $\omega \neq 0$ Deviation Law (Theorem 5.6)")
    ax1.set_xlabel(r"Dimensionless Bohr frequency $\beta\omega$")
    ax1.set_ylabel(r"$\mathcal{E}_\sigma^{(\pm\omega)}(O)\,/\,\mathcal{E}_{\mathrm{naive}}^{(\pm\omega)}(O)$")
    ax1.set_xlim(-0.1, 4.1)
    ax1.set_ylim(0.20, 1.08)
    ax1.grid(True, alpha=0.25, lw=0.6)
    ax1.legend(loc="lower left", frameon=True, framealpha=0.92)

    # Panel (b): Boltzmann-commutator prefactor (1/2)(1 + exp(-beta|omega|/2))^2
    pref = 0.5 * (1.0 + np.exp(-x / 2.0)) ** 2
    ax2.plot(x, pref, color="#196f3d", lw=2.0,
             label=r"$\frac{1}{2}(1 + e^{-\beta|\omega|/2})^2$")
    ax2.axhline(2.0, color="#c0392b", ls="--", lw=1.0, label=r"Temperature-uniform ceiling $= 2$ ($\omega=0$)")
    ax2.axhline(0.5, color="#555555", ls=":", lw=1.0, label=r"Low-temperature asymptote $= 1/2$")

    pts_b = [
        (0.0, 2.0, r"$q=1\,(2)$", (0.20, 1.88)),
        (4.0 * np.log(2.0), 25.0 / 32.0, r"$q=1/2\,(25/32)$", (2.10, 0.96)),
    ]
    ax2.scatter([p[0] for p in pts_b], [p[1] for p in pts_b], color="#c0392b", s=28, zorder=5)
    for xb, yb, lbl, (tx, ty) in pts_b:
        ax2.annotate(lbl, xy=(xb, yb), xytext=(tx, ty), fontsize=7.8,
                     color="#222222", arrowprops=dict(arrowstyle="-", color="#777777", lw=0.6))

    ax2.set_title(r"(b) Boltzmann-Commutator Prefactor (Theorem 4.3)")
    ax2.set_xlabel(r"Dimensionless Bohr frequency $\beta|\omega|$")
    ax2.set_ylabel(r"Prefactor $\frac{1}{2}(1+e^{-\beta|\omega|/2})^2$")
    ax2.set_xlim(-0.1, 4.1)
    ax2.set_ylim(0.35, 2.18)
    ax2.grid(True, alpha=0.25, lw=0.6)
    ax2.legend(loc="upper right", frameon=True, framealpha=0.92)

    fig.tight_layout(pad=1.2)
    fig.savefig(OUT_DIR / "fig1_sech_and_boltzmann.pdf", bbox_inches="tight")
    plt.close(fig)


def g_func(u: np.ndarray) -> np.ndarray:
    x = 2.0 * np.sqrt(u)
    out = np.zeros_like(u, dtype=float)
    mask = x > 0
    xm = x[mask]
    out[mask] = 0.5 * (1.0 + xm) * np.log(1.0 + xm) + 0.5 * (1.0 - xm) * np.log(1.0 - xm)
    return out


def gp_func(u: np.ndarray) -> np.ndarray:
    x = 2.0 * np.sqrt(u)
    out = np.full_like(u, 2.0, dtype=float)
    mask = x > 0
    xm = x[mask]
    out[mask] = np.log((1.0 + xm) / (1.0 - xm)) / xm
    return out


def make_fig2() -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(9.2, 3.6), dpi=300)

    # Panel (a): Nonlinear two-level floor r^{(0)}(rho) / (2*Gamma_0) > 1
    frac = np.linspace(0.01, 0.985, 400)
    styles = [
        (0.50, "#1f4e79", "-", r"$p = 1/2$ ($a = 0$)"),
        (0.70, "#196f3d", "--", r"$p = 7/10$ ($a = 1/5$)"),
        (0.85, "#b76e1d", "-.", r"$p = 17/20$ ($a = 7/20$)"),
    ]
    for p, col, ls, lbl in styles:
        a = abs(p - 0.5)
        cmax = np.sqrt(p * (1.0 - p))
        u0 = np.full_like(frac, a * a)
        u1 = a * a + (frac * cmax) ** 2
        ratio = gp_func(u1) * (u1 - u0) / (g_func(u1) - g_func(u0))
        ax1.plot(frac, ratio, color=col, ls=ls, lw=1.9, label=lbl)

    ax1.axhline(1.0, color="#c0392b", ls=":", lw=1.2, label=r"Exact MLSI floor $= 1$ ($r^{(0)} > 2\Gamma_0$)")
    ax1.set_title(r"(a) Nonlinear Two-Level $\omega=0$ Floor (Theorem 6.3)")
    ax1.set_xlabel(r"Normalized coherence $|c|\,/\,\sqrt{p(1-p)}$")
    ax1.set_ylabel(r"Ratio $r^{(0)}(\rho)\,/\,(2\Gamma_0)$")
    ax1.set_xlim(0.0, 1.0)
    ax1.set_ylim(0.92, 3.6)
    ax1.grid(True, alpha=0.25, lw=0.6)
    ax1.legend(loc="upper left", frameon=True, framealpha=0.92)

    # Panel (b): Qutrit directionality separation kappa_down / kappa_up = eta^2
    eta = np.logspace(-2.2, 0.0, 300)
    ax2.loglog(eta, eta ** 2, color="#1f4e79", lw=2.0, label=r"Exact ratio $\kappa_\downarrow / \kappa_\uparrow \leq \eta^2$")
    ax2.axhline(1e-3, color="#888888", ls="--", lw=0.9, label=r"$10^{-3}$ separation benchmark")
    eta_w = 1.0 / 32.0
    ax2.scatter([eta_w], [eta_w ** 2], color="#c0392b", s=34, zorder=5,
                label=r"Exact witness $\eta = 1/32 \Rightarrow 1/1024$")
    ax2.annotate(r"$(\frac{1}{32},\, \frac{1}{1024})$",
                 xy=(eta_w, eta_w ** 2), xytext=(0.06, 0.00028), fontsize=8.0,
                 color="#222222", arrowprops=dict(arrowstyle="->", color="#c0392b", lw=0.8))
    ax2.text(0.0085, 0.16, r"At $\eta=0$: exact dark subspace" + "\n" + r"$\kappa_\downarrow(\epsilon) = 0 < \kappa_\uparrow(\epsilon)$",
             fontsize=8.0, bbox=dict(boxstyle="round,pad=0.3", fc="#f8f9fa", ec="#aaaaaa", lw=0.7))

    ax2.set_title(r"(b) Qutrit $\mathrm{REG}^+$ Directionality (Theorem 4.5)")
    ax2.set_xlabel(r"Coupling asymmetry parameter $\eta$")
    ax2.set_ylabel(r"Upper bound on $\kappa_\downarrow(\epsilon)\,/\,\kappa_\uparrow(\epsilon)$")
    ax2.set_xlim(0.006, 1.15)
    ax2.set_ylim(4e-5, 1.5)
    ax2.grid(True, which="both", alpha=0.22, lw=0.5)
    ax2.legend(loc="lower right", frameon=True, framealpha=0.92)

    fig.tight_layout(pad=1.2)
    fig.savefig(OUT_DIR / "fig2_nonlinear_floor_and_directionality.pdf", bbox_inches="tight")
    plt.close(fig)


if __name__ == "__main__":
    make_fig1()
    make_fig2()
    print(f"Generated vector PDF figures in {OUT_DIR}")
