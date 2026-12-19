#!/usr/bin/env python3
"""Vector diagrams of the analytical formulas in the paper."""
from pathlib import Path
import math

import matplotlib as mpl
import matplotlib.pyplot as plt
from matplotlib.patches import Circle, FancyArrowPatch
import numpy as np
from scipy.optimize import brentq


ROOT = Path(__file__).resolve().parent
SHADE = "#eaf3f6"
BLUE = "#126482"
TEAL = "#007a69"
RED = "#ba4422"
GOLD = "#ae700b"
DARK = "#20303a"
GREY = "#80929e"
LIGHT = "#d0dce2"
mpl.rcParams.update({"font.size": 10.3, "font.family": "DejaVu Sans",
                     "mathtext.fontset": "stix", "axes.spines.top": False,
                     "axes.spines.right": False, "axes.labelcolor": DARK,
                     "axes.edgecolor": GREY, "axes.titlepad": 7,
                     "text.color": DARK, "xtick.color": DARK, "ytick.color": DARK,
                     "xtick.labelsize": 9.1, "ytick.labelsize": 9.1,
                     "xtick.major.size": 2.6, "ytick.major.size": 2.6,
                     "axes.linewidth": .65, "pdf.fonttype": 42,
                     "lines.solid_capstyle": "round", "savefig.bbox": "tight",
                     "savefig.pad_inches": .03})


def save(fig, name):
    fig.savefig(ROOT / (name + ".pdf"),
                metadata={"Creator": "Matplotlib", "CreationDate": None, "ModDate": None})
    plt.close(fig)


def project(x, y):
    h = 1 + np.sqrt(1+x*x+y*y)
    return x/h, y/h


def orbit(B, Q):
    """Parameterize both sides of an oval exactly by log q."""
    def x2(t):
        q = np.exp(t)
        if B == 0:
            return 2*(Q-q+t-math.log(Q))
        return 2*((Q/(1-2*B)+1/(2*B))*np.expm1(2*B*(t-math.log(Q)))+(Q-q)/(1-2*B))
    left = brentq(x2, -150, 0)
    t = left + (math.log(Q)-left)*(1-np.cos(np.linspace(0, math.pi, 1300)))/2
    x = np.sqrt(np.maximum(0, x2(t)))
    y = np.exp(t)-1
    return project(np.r_[x, -x[::-1]], np.r_[y, y[::-1]])


def pieces(ax, x, y, arrows, color=BLUE):
    ax.plot(x, y, lw=1.8, color=color, zorder=3)
    # Put arrow tips at fixed fractions of length in the plotted disc.
    length = np.r_[0, np.hypot(np.diff(x), np.diff(y)).cumsum()]
    for u in arrows:
        at = u*length[-1]
        start = tuple(np.interp(at-.083, length, v) for v in (x, y))
        end = tuple(np.interp(at+.065, length, v) for v in (x, y))
        ax.add_patch(FancyArrowPatch(start, end, arrowstyle="-|>", mutation_scale=10,
                                     color=color, shrinkA=0, shrinkB=0, lw=1.3,
                                     zorder=5, clip_on=False))


def graphics():
    fig, axes = plt.subplots(1, 3, figsize=(6.35, 2.42), layout="constrained",
                             gridspec_kw={"wspace": .046})
    theta = np.linspace(0, np.pi, 1401)
    for ax, B, name in zip(axes, [-.08, 0, .08],
                           [r"$F(-B)$", r"$H_{14}^3$", r"$H_{13}^3$"]):
        ax.axis("off")
        ax.set(xlim=(-1.10, 1.10), ylim=(-1.07, 1.26), aspect="equal")
        ax.add_patch(Circle((0, 0), 1, facecolor="#fafcfd", ec=LIGHT, lw=.9))
        for Q in (1.9, 3.4, 6.2):
            ax.plot(*orbit(B, Q), color=GREY, lw=.68, alpha=.87, zorder=2)
        ax.scatter(0, 0, s=14, color=DARK, zorder=5)
        if B < 0:
            D = -B
            x = np.linspace(1, -1, 1501)/np.sqrt(D)
            ya = (1+2*D)*(1-D*x*x)/(2*D)-1
            top = project(x, ya)
            low = project(-x, -np.ones_like(x))
            sx, sy = project(x[[0, -1]], np.array([-1., -1.]))
            ax.scatter(sx, sy, marker="s", s=22, edgecolor="white", linewidth=.55,
                       color=RED, zorder=6)
        else:
            top = np.cos(theta), np.sin(theta)
            # The lower circle through (-1,0), (0,1-sqrt(2)), (1,0).
            u = np.linspace(-1, 1, 1501)
            low = u, 1-np.sqrt(2-u*u)
            ax.scatter(0, 1, marker="o", s=26, edgecolor=BLUE, linewidth=1.2,
                       color="white", zorder=6, clip_on=False)
            ax.scatter([-1, 1], [0, 0], marker="s" if B else "D", s=28,
                       edgecolor="white", linewidth=.55, color=RED if B else GOLD,
                       zorder=6, clip_on=False)
        pieces(ax, *top, [.265, .735])
        pieces(ax, *low, [.35, .70])
        sign = "<" if B < 0 else ">" if B > 0 else "="
        ax.text(0, 1.13, name + r"$\quad B" + sign + "0$", fontsize=12.9,
                ha="center", va="bottom")
        ax.text(0, -.63, r"$q=0$", fontsize=11, ha="center", color=BLUE)
    save(fig, "boundaries")


def grid(ax):
    ax.grid(axis="y", color=LIGHT, lw=.48, zorder=0)
    ax.tick_params(axis="both", direction="out")
    ax.set_axisbelow(True)


def profile():
    fig, axes = plt.subplots(1, 2, figsize=(6.5, 2.47), layout="constrained",
                             gridspec_kw={"wspace": .055})
    r = (1+np.sqrt(5))/2
    p, q = 1+r*r, 1+1/(r*r)
    u0 = (q/p)**(1/(p-q))
    m = u0**q-u0**p
    lam = lambda u: u**q-u**p-m/2
    # Both halves of the zero set include the exact maximum of the profile.
    u = np.unique(np.r_[np.linspace(0, 1.12, 1801), u0, 1.])
    ax = axes[0]
    grid(ax)
    ax.set_xlim(0, 1.11)
    ax.set_ylim(-.54, 1.22)
    ax.set_xticks([0, .25, .5, .75, 1], ["0", ".25", ".50", ".75", "1"])
    ax.set_yticks([-.5, 0, .5, 1])
    ax.set_xlabel(r"$u=(s-\tau)/t_c$", fontsize=11)
    ax.set_title(r"Rescaled arrival difference", fontsize=10)
    ax.axhline(0, color=GREY, lw=.9)
    for a, color, style in [(-.5, GOLD, "--"), (0, BLUE, "-"), (.5, RED, "--")]:
        ax.plot(u, lam(u)/m-a, color=color, lw=1.6, ls=style)
    ax.text(.035, .72, r"$\lambda=-m_c/2$", color=GOLD, fontsize=10)
    ax.text(.55, .22, r"$\lambda=0$", color=BLUE, fontsize=10)
    ax.text(.53, -.32, r"$\lambda=m_c/2$", color=RED, fontsize=10)
    ax.set_ylabel(r"$(f/M_c)/m_c$", fontsize=11)
    ax = axes[1]
    grid(ax)
    ax.axvspan(-.5, .5, color=SHADE, lw=0)
    ax.axvline(0, color=GREY, ls=":", lw=1.2)
    ax.plot(lam(u[u >= u0])/m, u[u >= u0], lw=1.8, color=TEAL)
    ax.plot(lam(u[u <= u0])/m, u[u <= u0], lw=1.8, ls="--", color=RED)
    ax.scatter([-.5], [0], s=25, facecolors="white", edgecolors=RED, lw=1.2, zorder=5)
    ax.scatter([.5], [u0], s=21, color=DARK, zorder=5)
    ax.set(xlim=(-.95, .95), ylim=(1.14, -.12))
    ax.set_xticks([-.5, 0, .5])
    ax.set_yticks([0, .5, 1])
    ax.set_xlabel(r"$\lambda/m_c$", fontsize=11)
    ax.set_ylabel(r"$u$", rotation=0, labelpad=8, fontsize=11)
    ax.set_title("Two outer cycles", fontsize=10)
    ax.text(-.43, -.018, "loop", color=RED, va="center", fontsize=8.3)
    ax.text(.55, u0, "fold", va="center", fontsize=8.3)
    ax.text(-.46, .41, "repelling", color=RED, fontsize=8.3)
    ax.text(-.46, .75, "attracting", color=TEAL, fontsize=8.3)
    save(fig, "profile")


def distance():
    fig, axes = plt.subplots(1, 2, figsize=(6.52, 2.3), layout="constrained",
                             gridspec_kw={"wspace": .075})
    ax = axes[0]
    grid(ax)
    theta = np.linspace(0, np.pi/2, 800)
    for d, style, color in [(.08, ":", GOLD), (.02, "--", RED), (.005, "-", BLUE)]:
        x = np.sqrt(d*(1+d))*np.cos(theta)
        y = d*np.sin(theta)
        error = (np.arctan(y+np.hypot(x, d))-np.arctan(y+x))/d
        ax.plot(theta, error, style, color=color, lw=1.7, label=rf"$D={d:g}$")
    ax.set_xlim(0, np.pi/2)
    ax.set_ylim(0, 1.02)
    ax.set_xticks([0, np.pi/4, np.pi/2], ["0", r"$\pi/4$", r"$\pi/2$"])
    ax.set_yticks([0, .5, 1])
    ax.set_xlabel(r"Polar angle $\theta$", fontsize=9.5)
    ax.set_title(r"Meridian gap divided by $D$", fontsize=10)
    ax.legend(loc="upper left", frameon=False, fontsize=8.4)
    ax = axes[1]
    grid(ax)
    v = np.linspace(.5, 1, 700)
    x, y = np.hypot(1-v, v), 1-np.sqrt(v)
    ax.fill_between(x, y, .32, color=SHADE, lw=0)
    ax.plot(x, y, color=BLUE, lw=1.8)
    ax.scatter([x[0], 1], [y[0], 0], s=21, color=BLUE, zorder=4)
    ax.set_xlim(.68, 1.025)
    ax.set_ylim(-.006, .32)
    ax.set_xticks([1/np.sqrt(2), .85, 1], [r"$1/\sqrt{2}$", r"$.85$", "1"])
    ax.set_yticks([0, .1, .2, .3], ["0", "0.1", "0.2", "0.3"])
    ax.set_xlabel(r"Coefficient ratio $r$", fontsize=9.5)
    ax.set_title(r"Sharp lower bound for $s_D/\sqrt{D}$", fontsize=10)
    ax.text(.795, .034, "excluded", color=RED, fontsize=8.5, ha="center")
    ax.annotate("attained", xy=(.84, 1-np.sqrt((1+np.sqrt(2*.84**2-1))/2)), xytext=(.87, .23), fontsize=8.5,
                color=BLUE, arrowprops={"color": BLUE, "arrowstyle": "->", "lw": .8})
    save(fig, "distances")


if __name__ == "__main__":
    graphics()
    profile()
    distance()
