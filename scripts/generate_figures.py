"""Generate publication-grade vector PDF figures for ARR-2026-2TBRDN2DE598KSXD v2."""
from __future__ import annotations

import math
import pathlib
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import matplotlib.patches as mpatches

ROOT = pathlib.Path(__file__).resolve().parent.parent
FIG_DIR = ROOT / "figures"
FIG_DIR.mkdir(parents=True, exist_ok=True)

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 9.5,
    "axes.titlesize": 10.5,
    "axes.labelsize": 9.5,
    "legend.fontsize": 8.2,
    "xtick.labelsize": 8.5,
    "ytick.labelsize": 8.5,
    "pdf.fonttype": 42,
    "ps.fonttype": 42,
})


def make_fig1() -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.2, 3.85), dpi=300)

    # Panel (a): Nullity fraction (q^m - q) / q^m = 1 - q^(1-m) across depth m
    ms = [1, 2, 3, 4, 5]
    colors = {2: "#1f4e79", 3: "#b85c00", 4: "#2a7b4c"}
    markers = {2: "o", 3: "s", 4: "^"}
    for q in (2, 3, 4):
        frac_ferro = [1.0 - (q ** (1 - m)) for m in ms]
        frac_crit = [1.0 - (q ** (-m)) for m in ms]
        ax1.plot(ms, frac_ferro, color=colors[q], marker=markers[q], linewidth=1.8,
                 label=rf"$q={q}$ ferro ($\beta>0$): $1-q^{{1-m}}$")
        ax1.plot(ms, frac_crit, color=colors[q], linestyle="--", linewidth=1.1, alpha=0.72,
                 label=rf"$q={q}$ crit ($\beta=0$): $1-q^{{-m}}$")
    ax1.annotate("Identity quotient\n($m=1$, ferro: 0% null)",
                 xy=(1, 0.0), xytext=(1.45, 0.16),
                 arrowprops=dict(arrowstyle="->", color="#333333", lw=0.9),
                 fontsize=8.0, color="#222222")
    ax1.set_xticks(ms)
    ax1.set_ylim(-0.05, 1.06)
    ax1.set_xlabel(r"Half-space temporal depth $m$")
    ax1.set_ylabel(r"Null-space fraction $\dim(\mathcal{N}_m) / \dim(\mathcal{A}_m)$")
    ax1.set_title(r"(a) Exact GNS Null-Space Collapse Across $(q, m)$")
    ax1.grid(True, linestyle=":", alpha=0.45)
    ax1.legend(loc="lower right", frameon=True, framealpha=0.92, ncol=1, fontsize=7.4)

    # Panel (b): Potts spectral contraction ratio r_q(beta) = (e^beta - 1)/(e^beta + q - 1)
    betas = [0.02 * i for i in range(1, 176)]
    q_colors = {2: "#1f4e79", 3: "#b85c00", 4: "#2a7b4c", 6: "#7b2d8e"}
    for q in (2, 3, 4, 6):
        if q == 2:
            # Standard Potts parameterization a=e^beta, b=1 => r_q = (e^beta - 1)/(e^beta + q - 1)
            rs = [(math.exp(beta) - 1.0) / (math.exp(beta) + q - 1.0) for beta in betas]
            ax2.plot(betas, rs, color=q_colors[q], linewidth=1.9,
                     label=r"$q=2$: $r_2 = \tanh(\beta/2)$")
        else:
            rs = [(math.exp(beta) - 1.0) / (math.exp(beta) + q - 1.0) for beta in betas]
            ax2.plot(betas, rs, color=q_colors[q], linewidth=1.7,
                     label=rf"$q={q}$: $r_{{{q}}} = \frac{{e^\beta - 1}}{{e^\beta + {q-1}}}$")
    # Mark exact Pythagorean rational unitary points: r_2=1/4 (a/b=5/3 -> beta=ln(5/3)), r_3=4/25 (a/b=11/7)
    b_q2 = math.log(5.0 / 3.0)
    b_q3 = math.log(11.0 / 7.0)
    ax2.scatter([b_q2, b_q3], [0.25, 4.0 / 25.0], color=["#1f4e79", "#b85c00"], zorder=5, s=36, edgecolor="white", linewidth=0.7)
    ax2.annotate(r"$(q=2, \frac{a}{b}=\frac{5}{3})$: $r_2=\frac{1}{4}$",
                 xy=(b_q2, 0.25), xytext=(b_q2 + 0.35, 0.16),
                 arrowprops=dict(arrowstyle="->", color="#1f4e79", lw=0.8), fontsize=7.8, color="#1f4e79")
    ax2.annotate(r"$(q=3, \frac{a}{b}=\frac{11}{7})$: $r_3=\frac{4}{25}$",
                 xy=(b_q3, 0.16), xytext=(b_q3 + 0.52, 0.04),
                 arrowprops=dict(arrowstyle="->", color="#b85c00", lw=0.8), fontsize=7.8, color="#b85c00")
    ax2.set_xlim(0.0, 3.5)
    ax2.set_ylim(0.0, 1.02)
    ax2.set_xlabel(r"Potts coupling $\beta = \ln(a/b) > 0$")
    ax2.set_ylabel(r"Fluctuation contraction ratio $r_q(\beta)$")
    ax2.set_title(r"(b) Transfer Contraction & Exact Rational-Square Points")
    ax2.grid(True, linestyle=":", alpha=0.45)
    ax2.legend(loc="upper left", frameon=True, framealpha=0.92, fontsize=8.0)

    fig.tight_layout(pad=1.2)
    fig.savefig(FIG_DIR / "fig1_nullspace_and_spectrum.pdf", bbox_inches="tight")
    plt.close(fig)


def make_fig2() -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.2, 3.85), dpi=300)

    # Panel (a): Commutative GNS Reconstruction & Shift-Intertwining Diagram
    ax1.set_xlim(0, 10)
    ax1.set_ylim(0, 7.2)
    ax1.axis("off")
    ax1.set_title(r"(a) Commutative Depth-Inclusion, Shift, and GNS Isometry", pad=6)

    def box(ax, x, y, w, h, text, fc="#eef4fa", ec="#1f4e79"):
        rect = mpatches.FancyBboxPatch((x, y), w, h, boxstyle="round,pad=0.18", facecolor=fc, edgecolor=ec, lw=1.3)
        ax.add_patch(rect)
        ax.text(x + w / 2, y + h / 2, text, ha="center", va="center", fontsize=8.4)

    box(ax1, 0.4, 4.9, 3.1, 1.35, r"$\mathcal{A}_m = \mathbb{C}^{\Sigma^m}$" + "\n" + r"($\dim = q^m$)", "#f0f5fa", "#1f4e79")
    box(ax1, 6.3, 4.9, 3.3, 1.35, r"$\mathcal{A}_{m+1} = \mathbb{C}^{\Sigma^{m+1}}$" + "\n" + r"($\dim = q^{m+1}$)", "#f0f5fa", "#1f4e79")
    box(ax1, 0.4, 2.5, 3.1, 1.25, r"$\mathcal{A}_m / \mathcal{N}_m$" + "\n" + r"(Direct GNS Quot)", "#fdf5e6", "#b85c00")
    box(ax1, 6.3, 2.5, 3.3, 1.25, r"$\mathcal{A}_{m+1} / \mathcal{N}_{m+1}$" + "\n" + r"(Direct GNS Quot)", "#fdf5e6", "#b85c00")
    box(ax1, 2.5, 0.25, 4.9, 1.35, r"$(\mathbb{C}^q,\; \langle\cdot,\cdot\rangle_{r_q}) \;\cong_{\mathrm{iso}}\; (\mathbb{C}^q, \langle\cdot,\cdot\rangle_{\mathrm{Eucl}})$" + "\n" + r"$\widehat{T} = \mathrm{diag}(1,\, r_q,\, \dots,\, r_q)$", "#eaf7ef", "#2a7b4c")

    # Arrows
    ax1.annotate("", xy=(6.2, 5.8), xytext=(3.6, 5.8), arrowprops=dict(arrowstyle="->", lw=1.3, color="#1f4e79"))
    ax1.text(4.9, 6.08, r"$\iota_{m,m+1}$ (depth emb.)", ha="center", fontsize=8.0, color="#1f4e79")
    ax1.annotate("", xy=(6.2, 5.25), xytext=(3.6, 5.25), arrowprops=dict(arrowstyle="->", lw=1.3, color="#8b1e3f"))
    ax1.text(4.9, 4.82, r"$\tau$ (time shift)", ha="center", fontsize=8.0, color="#8b1e3f")

    ax1.annotate("", xy=(1.95, 3.85), xytext=(1.95, 4.8), arrowprops=dict(arrowstyle="->", lw=1.2, color="#444444"))
    ax1.text(1.32, 4.32, r"$\pi_m$", ha="center", fontsize=8.2)
    ax1.annotate("", xy=(7.95, 3.85), xytext=(7.95, 4.8), arrowprops=dict(arrowstyle="->", lw=1.2, color="#444444"))
    ax1.text(8.55, 4.32, r"$\pi_{m+1}$", ha="center", fontsize=8.2)

    ax1.annotate("", xy=(6.2, 3.38), xytext=(3.6, 3.38), arrowprops=dict(arrowstyle="->", lw=1.3, color="#1f4e79"))
    ax1.text(4.9, 3.60, r"$\overline{\iota}$ (isometry)", ha="center", fontsize=7.8, color="#1f4e79")
    ax1.annotate("", xy=(6.2, 2.86), xytext=(3.6, 2.86), arrowprops=dict(arrowstyle="->", lw=1.3, color="#8b1e3f"))
    ax1.text(4.9, 2.46, r"$\overline{\tau} \leftrightarrow \widehat{T}$ ($\leq 1$)", ha="center", fontsize=7.8, color="#8b1e3f")

    ax1.annotate("", xy=(3.7, 1.7), xytext=(2.2, 2.45), arrowprops=dict(arrowstyle="->", lw=1.3, color="#2a7b4c"))
    ax1.text(2.25, 1.95, r"$\overline{\widehat{\Phi}_m}$", ha="center", fontsize=8.3, color="#2a7b4c")
    ax1.annotate("", xy=(6.2, 1.7), xytext=(7.7, 2.45), arrowprops=dict(arrowstyle="->", lw=1.3, color="#2a7b4c"))
    ax1.text(7.72, 1.95, r"$\overline{\widehat{\Phi}_{m+1}}$", ha="center", fontsize=8.3, color="#2a7b4c")

    # Panel (b): Perron-Consistency Dichotomy (Open vs Perron boundary on K_field)
    labels = [
        r"$q=2$ Open" + "\n" + r"$K=[[5,2],[2,2]]$",
        r"$q=2$ Perron" + "\n" + r"$\psi=(2,1)$",
        r"$q=3$ Open" + "\n" + r"$K_3=uu^\top+I$",
        r"$q=3$ Perron" + "\n" + r"$\psi=(3,2,1)$",
    ]
    defects = [30, 0, 360, 0]
    bar_colors = ["#c0392b", "#2a7b4c", "#c0392b", "#2a7b4c"]
    xs = [0, 1, 2, 3]
    bars = ax2.bar(xs, defects, color=bar_colors, width=0.56, edgecolor="#222222", linewidth=0.8)
    for x, val in zip(xs, defects):
        label_txt = rf"Defect $= {val}$" if val > 0 else "Exact $0$\n(Restored)"
        ax2.text(x, val + 12, label_txt, ha="center", va="bottom", fontsize=8.0,
                 color="#8b1e1e" if val > 0 else "#1e663e", fontweight="bold")
    ax2.set_xticks(xs)
    ax2.set_xticklabels(labels, fontsize=8.1)
    ax2.set_ylim(0, 430)
    ax2.set_ylabel(r"Depth-inclusion defect $|(\Phi_3(\iota A))(0)|$")
    ax2.set_title(r"(b) Perron-Consistency Dichotomy ($h \neq 0$)")
    ax2.grid(True, axis="y", linestyle=":", alpha=0.45)

    fig.tight_layout(pad=1.2)
    fig.savefig(FIG_DIR / "fig2_quotient_and_perron_commutativity.pdf", bbox_inches="tight")
    plt.close(fig)


if __name__ == "__main__":
    make_fig1()
    make_fig2()
    print("Generated fig1_nullspace_and_spectrum.pdf and fig2_quotient_and_perron_commutativity.pdf")
