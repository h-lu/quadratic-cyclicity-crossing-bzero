#!/usr/bin/env python3
"""Schematic branches in Theorem 3. Coordinates have no metric meaning."""
from pathlib import Path

import matplotlib as mpl
import matplotlib.pyplot as plt
import numpy as np


ROOT = Path(__file__).resolve().parent
INK, BLUE, TEAL, RED = "#20303a", "#126482", "#007a69", "#ba4422"
LEFT, BH, BF, RIGHT = -1.79, -1., 1., 1.79
FOLD, AMPLITUDE = .905, .366
REPELLING = (0, (3.6, 1.8))
mpl.rcParams.update({
    "font.family": "DejaVu Sans",
    "font.size": 9.4,
    "mathtext.fontset": "stix",
    "axes.spines.top": False,
    "axes.spines.right": False,
    "axes.edgecolor": "#80929e",
    "axes.linewidth": .65,
    "axes.labelcolor": INK,
    "text.color": INK,
    "xtick.color": INK,
    "xtick.major.size": 3.,
    "pdf.fonttype": 42,
    "lines.solid_capstyle": "round",
    "lines.dash_capstyle": "round",
    "savefig.bbox": "tight",
    "savefig.pad_inches": .03,
})


def branches():
    """Return the three plotted arcs, including the two marked endpoints.

    A signed parameter through the fold gives a single smooth parabola.
    The outer branch ends in the excluded saddle loop at signed parameter 1.
    """
    x = np.linspace(LEFT, RIGHT, 401)
    inner = x, .195 + .012 * x
    u = np.linspace(-np.sqrt((BF - LEFT) / (BF - BH)), 0., 601)
    v = np.linspace(0., 1., 501)

    def arc(t):
        return BF - (BF - BH) * t**2, FOLD + AMPLITUDE * t

    return inner, arc(u), arc(v)


def main():
    inner, middle, outer = branches()
    fig, ax = plt.subplots(figsize=(6.2, 2.23), layout="constrained")
    ax.set_xlim(LEFT, RIGHT)
    ax.set_ylim(.042, 1.44)
    ax.set_xticks([BH, 0, BF], [r"$B_h$", r"$0$", r"$B_f$"], fontsize=11)
    ax.set_yticks([])
    ax.set_xlabel(r"$B$", fontsize=12, loc="right", labelpad=-12)
    ax.set_ylabel("Nesting order", labelpad=7)
    for x in (BH, 0., BF):
        ax.axvline(x, color="#a2b2bd", lw=.8, ls=(0, (2, 2.6)), zorder=0)

    ax.plot(*inner, lw=1.85, color=BLUE, linestyle=REPELLING)
    ax.plot(*middle, lw=1.85, color=TEAL)
    ax.plot(*outer, lw=1.85, color=RED, linestyle=REPELLING)
    ax.scatter([BH], [outer[1][-1]], s=31, facecolors="white",
               edgecolors=RED, linewidths=1.35, zorder=4)
    ax.scatter([BF], [FOLD], s=29, color=INK, zorder=4)

    ax.text(BH - .081, outer[1][-1], "saddle loop", color=RED,
            ha="right", va="center")
    ax.text(BF + .085, FOLD, "fold", ha="left", va="center")
    for label, y, color in (("inner", .29, BLUE), ("middle", .70, TEAL),
                            ("outer", 1.328, RED)):
        ax.text(-.5, y, label, ha="center", va="center", color=color)

    fig.savefig(ROOT / "path-bifurcation.pdf",
                metadata={"Creator": "Matplotlib", "CreationDate": None,
                          "ModDate": None})
    plt.close(fig)


if __name__ == "__main__":
    main()
