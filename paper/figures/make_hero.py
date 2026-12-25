#!/usr/bin/env python3
"""Wide page-one graphic, drawn at print scale (6.51 in x 1.60 in).

Left: the oriented graph D_12, with u_0..u_5 on the outer hexagon and
v_0..v_5 on the inner one.  Middle: the deletion witness for the arc
u_0 -> u_1, whose colour classes {u_0, v_1} and {u_1, v_3} leave 10 colours.
Right: the even orders up to 36, marking those 8k + 4 where this paper
proves a deeply critical oriented clique exists.  The arcs and the witness
are rebuilt here from the definition and checked before drawing.
Writes hero.png and hero.out.
"""
# Standard Library
import math
import pathlib

# Third Party
import matplotlib

matplotlib.use('Agg')
import matplotlib.pyplot as plt  # noqa: E402
from matplotlib.patches import FancyArrowPatch, FancyBboxPatch  # noqa: E402

HERE = pathlib.Path(__file__).resolve().parent
W, H = 6.51, 1.60
NAVY, GOLD, INK, MUTED = '#1B4F72', '#D49B1A', '#1A1A1A', '#4A5568'
TINT, GREY = '#EDF3F7', '#7A94A8'
FS = 8.0


def dc12():
    """Arcs of D_12 with u_i = i and v_i = 6 + i."""
    out = []
    for i in range(6):
        out += [(i, (i + 1) % 6, 'uu'), (i, 6 + i, 'uv'),
                (6 + i, (i + 3) % 6, 'vu'), (6 + (i + 1) % 6, 6 + i, 'vv')]
    return out


def position(v):
    i, r, off = (v, 1.0, 0) if v < 6 else (v - 6, 0.55, 30)
    th = math.radians(90 - 60 * i - off)
    return r * math.cos(th), r * math.sin(th)


def arrow(ax, p, q, color, lw=0.7, ls='-', shrink=5.0):
    ax.add_patch(FancyArrowPatch(
        p, q, arrowstyle='-|>', mutation_scale=5, color=color, lw=lw,
        linestyle=ls, shrinkA=shrink, shrinkB=shrink, zorder=1))


def draw_graph(ax, arcs):
    colour = {'uu': NAVY, 'vv': NAVY, 'uv': GOLD, 'vu': GREY}
    for a, b, kind in arcs:
        arrow(ax, position(a), position(b), colour[kind])
    for v in range(12):
        x, y = position(v)
        ax.scatter([x], [y], s=16, color=NAVY if v < 6 else 'white',
                   edgecolor=NAVY, lw=0.8, zorder=3)
    for v, lab in ((0, r'$u_0$'), (6, r'$v_0$')):
        x, y = position(v)
        ax.text(x + 0.13, y + 0.10, lab, fontsize=FS, color=INK,
                va='center')
    ax.text(0, 1.30, r'$D_{12}$: %d arcs' % len(arcs), ha='center',
            va='bottom', fontsize=FS, color=INK)
    ax.set_xlim(-1.25, 1.25)
    ax.set_ylim(-1.20, 1.55)
    ax.set_aspect('equal')
    ax.set_axis_off()


def draw_witness(ax, arcs):
    """Arc ab = u_0 u_1 deleted; classes {a, x} and {b, y}."""
    arcset = {(a, b) for a, b, _ in arcs}
    a, b, x, y = 0, 1, 7, 9
    assert {(a, b), (b, x), (y, a)} <= arcset
    assert (x, y) not in arcset and (y, x) not in arcset
    pos = {a: (0.0, 0.44), x: (0.0, -0.14), b: (1.38, 0.44),
           y: (1.38, -0.14)}
    name = {a: r'$a=u_0$', x: r'$x=v_1$', b: r'$b=u_1$', y: r'$y=v_3$'}
    for cx in (0.0, 1.38):
        ax.add_patch(FancyBboxPatch(
            (cx - 0.44, -0.58), 0.88, 1.46,
            boxstyle='round,pad=0,rounding_size=0.22',
            facecolor=TINT, edgecolor=NAVY, lw=0.6, zorder=0))
    arrow(ax, pos[a], pos[b], GOLD, lw=0.9, ls='--', shrink=6)
    arrow(ax, pos[b], pos[x], NAVY, shrink=6)
    arrow(ax, pos[y], pos[a], NAVY, shrink=6)
    for v, (px, py) in pos.items():
        ax.scatter([px], [py], s=16, color=NAVY if v < 6 else 'white',
                   edgecolor=NAVY, lw=0.8, zorder=3)
        ax.text(px, py + (0.25 if py > 0 else -0.25), name[v],
                ha='center', va='center', fontsize=FS, color=INK)
    ax.text(0.69, 1.24, 'delete $ab$: %d colours' % (12 - 2),
            ha='center', va='bottom', fontsize=FS, color=INK)
    ax.text(0.69, -0.96, 'arcs between classes all point left',
            ha='center', va='center', fontsize=FS, color=MUTED)
    ax.set_xlim(-0.56, 1.94)
    ax.set_ylim(-1.20, 1.55)
    ax.set_axis_off()
    return a, b, x, y


def draw_orders(ax):
    evens = list(range(4, 38, 2))
    proved = [n for n in evens if n % 8 == 4 and n >= 12]
    for n in evens:
        if n == 4:
            ax.scatter([n], [0], s=22, marker='x', color=MUTED,
                       lw=0.9, zorder=2)
            continue
        done = n in proved
        ax.scatter([n], [0], s=26 if done else 12,
                   color=GOLD if done else 'white',
                   edgecolor=NAVY if done else MUTED, lw=0.8, zorder=2)
    ax.axhline(0, color=GREY, lw=0.6, zorder=1)
    ax.set_xticks(proved)
    ax.tick_params(labelsize=FS, length=2, pad=1)
    ax.set_yticks([])
    ax.set_ylim(-0.7, 0.7)
    ax.set_xlim(2.5, 37.5)
    for s in ('top', 'right', 'left'):
        ax.spines[s].set_visible(False)
    ax.set_title('even orders: filled = proved here ($8k+4$)',
                 fontsize=FS, pad=4)
    ax.text(0.5, -0.38,
            r'$\times$: order 4 excluded' + '\n' +
            r'$\circ$: outside this construction',
            transform=ax.transAxes, ha='center', va='top',
            fontsize=FS - 0.5, color=MUTED, linespacing=1.22)
    return proved


def main():
    plt.rcParams['font.family'] = 'DejaVu Sans'
    plt.rcParams['mathtext.fontset'] = 'dejavusans'
    arcs = dc12()
    assert len(arcs) == len({(a, b) for a, b, _ in arcs}) == 24
    fig = plt.figure(figsize=(W, H), dpi=300)
    draw_graph(fig.add_axes([0.005, 0.02, 0.27, 0.96]), arcs)
    wit = draw_witness(fig.add_axes([0.30, 0.02, 0.32, 0.96]), arcs)
    proved = draw_orders(fig.add_axes([0.655, 0.38, 0.33, 0.42]))
    fig.savefig(HERE / 'hero.png', dpi=300)
    plt.close(fig)
    receipt = [
        'hero.png %.3f in x %.3f in at 300 DPI (aspect %.3f)' % (W, H, W / H),
        'minimum label size %.1f pt at print scale' % FS,
        'D_12 arcs drawn: %d' % len(arcs),
        'witness (a, b, x, y) = %s' % (wit,),
        'proved even orders drawn: %s' % proved,
    ]
    (HERE / 'hero.out').write_text('\n'.join(receipt) + '\n')
    print('\n'.join(receipt))


if __name__ == '__main__':
    main()
