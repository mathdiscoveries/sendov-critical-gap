#!/usr/bin/env python3
"""Draw the unnumbered banner and Figures 1–3 for the Sendov paper.

The default input directory, ../data/, holds the certificate data, JSON
receipts, Lean inventory, comparator configuration and axioms.out transcript.
We check the transcript against the inventory count and permitted axioms.
The script supplies the main theorem list and checks each name against
comparator.json. It supplies the supporting tiers and abstract counts
separately from the paper's ledger. It does not read the trust manifest.

We reconstruct the witness polynomials by integrating the factored
derivatives from a to z in exact arithmetic over Q[i]. NumPy approximates
the roots for plotting. We compare the witness bounds and the quartic
piece types and endpoints with the quartic verifier receipt.

At the default 300 dpi the body canvases are 6.9 inches wide and the
banner canvas is 6.51 inches wide. The layout audit uses canvas coordinates.
TeX scales each image and its lettering at inclusion. The PNGs retain
resolution information but omit the Matplotlib software tag.
"""

# Standard Library
import argparse
from fractions import Fraction
import hashlib
import itertools
import json
import pathlib
import re
import sys
import time

# Third Party
import matplotlib

matplotlib.use('Agg')
import matplotlib.patches as mpatches  # noqa: E402
import matplotlib.pyplot as plt  # noqa: E402
import numpy as np  # noqa: E402

HERE = pathlib.Path(__file__).resolve().parent
DATA = HERE.parent / 'data'

FULL_WIDTH_IN = 6.9  # body canvas width
HERO_SIZE_IN = (6.51, 1.75)  # page-1 graphical abstract banner
HERO_MIN_PT = 8.5  # canvas font floor
BODY_MIN_PT = 7.0
NAMES = ('hero_graphic.png', 'discovery_architecture.png',
         'quartic_golden_certificate.png', 'schur_cohn_witnesses.png')

# Editorial palette shared with hughes-article.cls
NAVY = '#1B4F72'
DARK_NAVY = '#163A54'
GOLD = '#D49B1A'
DARK_GOLD = '#8C5B00'
AMBER_BG = '#FDF6E7'
GREEN = '#1E6B45'
GREEN_BG = '#EAF5EF'
RED = '#A62626'
RED_BG = '#FBEAEA'
TINT = '#EDF3F7'
PANEL = '#F2F4F6'
RULE = '#A6BCCB'
MUTED = '#4A5568'
INK = '#1A1A1A'
TEAL = '#2B7A78'
SLATE = '#5B8FB9'
PURPLE = '#7A3E9D'

ONE_THIRD = Fraction(1, 3)
THREE_TENTHS = Fraction(3, 10)
C4_LOWER = Fraction(31, 100)
C4_LOWER_F = float(C4_LOWER)

# Claim ledger synchronized with trust-boundary.json (10 main; 8 abstract,
# 7 proved and compared, Prop 3.3 cited; 20 supporting: 18 in full in
# Lean 4, Prop 4.4 given Borcea's bound, Prop 3.3 cited; 30 total claims;
# 46 compared theorems).
MAIN_RESULTS = (
    ('1.1', 'SendovGap.cubic_sendov_gap_exact'),
    ('1.2', 'SendovGap.quartic_sendov_gap_one_sixth'),
    ('1.3', 'SendovGap.quartic_two_sided_sandwich'),
    ('1.7', 'SendovGap.miller_nonconj_qi_n12'),
    ('1.8', 'SendovGap.twoChannelBdryThreshold_lt_three_over_two_n'),
    ('1.9', 'SendovGap.polar_strictly_implies_gt_xtGL'),
    ('1.10', 'SendovGap.sc2SingleClusterMargin_tendsto_slope'),
    ('1.11', 'SendovGap.borcea_two_variance_cannot_exceed_inv_n'),
    ('1.12', 'SendovGap.center_window_inv_n'),
    ('1.13', 'SendovGap.center_window_nat_log'),
)
SUPPORT_TIERS = (('Lean', 19), ('cited', 1), ('written proofs', 0),
                 ('Python certificate', 0))

# ---------------------------------------------------------------------------
# Exact arithmetic (Fractions over Q[i])
# ---------------------------------------------------------------------------


def qmul(x, y):
    return (x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0])


def qadd(x, y):
    return (x[0] + y[0], x[1] + y[1])


def qpoly_eval(p, z):
    acc = (Fraction(0), Fraction(0))
    for c in reversed(p):
        acc = qadd(qmul(acc, z), c)
    return acc


def qpoly_deriv(p):
    return [(p[k][0] * k, p[k][1] * k) for k in range(1, len(p))]


def antiderivative(a, crit):
    """p(z) = integral from a to z of n * prod (w - w_r)^{m_r} dw.

    Coefficients are listed from the constant term up; the result is
    checked exactly (p' = n * prod, p(a) = 0).
    """
    monic = [(Fraction(1), Fraction(0))]
    for (w, mult) in crit:
        neg = (-w[0], -w[1])
        for _ in range(mult):
            nxt = [(Fraction(0), Fraction(0))] * (len(monic) + 1)
            for i, c in enumerate(monic):
                nxt[i] = qadd(nxt[i], qmul(c, neg))
                nxt[i + 1] = qadd(nxt[i + 1], c)
            monic = nxt
    n = len(monic)
    p = [(Fraction(0), Fraction(0))] * (n + 1)
    a_q = (Fraction(a), Fraction(0))
    a_pow = (Fraction(1), Fraction(0))
    val = (Fraction(0), Fraction(0))
    for k in range(n):
        s = Fraction(n, k + 1)
        ck = (monic[k][0] * s, monic[k][1] * s)
        p[k + 1] = ck
        a_pow = qmul(a_pow, a_q)
        val = qadd(val, qmul(ck, a_pow))
    p[0] = (-val[0], -val[1])
    if qpoly_deriv(p) != [(c[0] * n, c[1] * n) for c in monic]:
        raise ValueError('antiderivative derivative mismatch')
    if qpoly_eval(p, a_q) != (0, 0):
        raise ValueError('antiderivative does not vanish at a')
    return p


def gap_upper(a, r_lo):
    """Upper bound (1 - r_lo) / (a (1 - a)) from a witness at basepoint a."""
    return (1 - r_lo) / (a * (1 - a))


def two_channel_threshold(n):
    """Two-channel boundary ceiling c_n^{2ch} (Theorem 1.8)."""
    return Fraction((n - 2) * (9 * n * n - 28 * n + 27),
                    6 * n * (n**3 - 4 * n * n + 6 * n - 5))


def xi_pol(n, c):
    return c + Fraction(n - 5, 6)


def xi_orig(n, c):
    return Fraction((2 * n - 3 - n * n * c) * (n - 1) * (n - 3),
                    n * (3 * n - 5))


def log3_floor_half(n):
    """Largest k with 2 * 3^k <= n, i.e. floor(log_3(n / 2)) for n >= 2."""
    k = 0
    while 2 * 3**(k + 1) <= n:
        k += 1
    return k


def dec(value, places, up):
    """Decimal string of a positive Fraction rounded up or down, so a
    printed bound stays true (`c <= dec(c, 4, up=True)`)."""
    scaled = Fraction(value) * 10**places
    q = -(-scaled.numerator // scaled.denominator) if up else int(scaled)
    return f'{q // 10**places}.{q % 10**places:0{places}d}'


def fmt_int(value):
    return f'{value:,}'


# ---------------------------------------------------------------------------
# Data loading
# ---------------------------------------------------------------------------


def load_json(datadir, name):
    return json.loads((datadir / name).read_text(encoding='utf-8'))


def build_witness(w):
    """Rebuild one Q[i] witness exactly; roots are floats for plotting."""
    n = w['n']
    a = Fraction(w['a'])
    r_lo = Fraction(w['R_lower'])
    crit = [((Fraction(c['re']), Fraction(c['im'])), c['mult'])
            for c in w['critical_points']]
    if sum(m for _, m in crit) != n - 1:
        raise ValueError(f'n = {n}: multiplicities do not sum to n - 1')
    min_d2 = min((x - a)**2 + y**2 for (x, y), _ in crit)
    if r_lo * r_lo > min_d2:
        raise ValueError(f'n = {n}: R_lower exceeds the critical radius')
    p = antiderivative(a, crit)
    coeffs = [complex(float(re), float(im)) for re, im in reversed(p)]
    return {
        'n': n,
        'family': w['family'],
        'a': a,
        'r_lo': r_lo,
        'c_up': gap_upper(a, r_lo),
        'crit': crit,
        'nonreal': any(im for _, im in p),
        'roots': np.roots(coeffs),
    }


def load_sources(datadir):
    """Load the figure data and check witness bounds and quartic pieces."""
    certs = load_json(datadir, 'certificates.json')
    qrec = load_json(datadir, 'quartic_verifier_receipt.json')
    m1 = load_json(datadir, 'm1_receipt.json')
    inventory = load_json(datadir, 'lean_inventory.json')
    comparator = load_json(datadir, 'comparator.json')
    axioms_text = (datadir / 'axioms.out').read_text(encoding='utf-8')

    wits = [build_witness(w) for w in certs['qi_witnesses']]
    nc12 = build_witness(certs['nonconjugate_qi_witness_n12'])
    by_n = {w['n']: w for w in wits}
    t3 = qrec['theorem_3_qi_upper_bounds']
    for row in t3['witnesses']:
        if Fraction(row['c_upper']) != by_n[row['n']]['c_up']:
            raise ValueError(f'n = {row["n"]}: bound differs from receipt')
    if Fraction(t3['nonconjugate_qi_witness']['c_upper']) != nc12['c_up']:
        raise ValueError('nonreal n = 12 bound differs from receipt')
    if any(w['nonreal'] for w in wits) or not nc12['nonreal']:
        raise ValueError('witness coefficient field mismatch')
    c25, c30 = by_n[25]['c_up'], by_n[30]['c_up']
    if not c30 < c25 < THREE_TENTHS < C4_LOWER:
        raise ValueError('separation chain fails')

    pieces = certs['quartic_pieces_c_31_100']
    t2 = qrec['theorem_2_quartic']
    for p, q in zip(pieces, t2['pieces'], strict=True):
        if (p['kind'], p['a_lo'], p['a_hi']) != (q['kind'], q['a_lo'],
                                                 q['a_hi']):
            raise ValueError('quartic pieces differ from the receipt')
    if Fraction(t2['c4_certified']) != C4_LOWER:
        raise ValueError('quartic constant differs from 31/100')
    if Fraction(t2['two_channel_ceiling']) != two_channel_threshold(4):
        raise ValueError('two-channel ceiling at n = 4 differs')

    lean = lean_summary(inventory, comparator, axioms_text)
    return {
        'pieces': pieces,
        'piece_mins': t2['pieces'],
        'q4_checks': t2['total_bernstein_checks'],
        'defeat': t2['two_channel_defeat_witness'],
        'wits': wits,
        'by_n': by_n,
        'nc12': nc12,
        'windows': qrec['theorem_4_all_n_multi_channel']
        ['logarithmic_center_windows'],
        'companion': m1['certified_degrees_4_to_20'],
        'lean': lean,
    }


def lean_summary(inventory, comparator, axioms_text):
    """Library tallies from the inventory, comparator and axiom listing."""
    std = set(comparator['permitted_axioms'])
    deps = re.findall(r"^'(SendovGap\.[^']+)' (?:depends on axioms: "
                      r"\[([^\]]*)\]|does not depend on any axioms)",
                      axioms_text, re.M)
    decls = len(deps)
    for name, used in deps:
        if not {s.strip() for s in used.split(',') if s.strip()} <= std:
            raise ValueError(f'nonstandard axiom in {name}')
    if 'sorryAx' in axioms_text or 'ofReduceBool' in axioms_text:
        raise ValueError('sorry or native_decide in the axiom listing')
    files = inventory['files']
    public = sum(f['public_decls'] for f in files)
    if public != decls:
        raise ValueError(f'inventory {public} vs axioms.out {decls}')
    compared = set(comparator['theorem_names'])
    main_cmp = 0
    for label, name in MAIN_RESULTS:
        if name is not None:
            if name not in compared:
                raise ValueError(f'Theorem {label}: {name} not compared')
            main_cmp += 1
    return {
        'files': len(files),
        'verify_files': sum(1 for f in files
                            if f['path'] != 'SendovGap/Sanity.lean'),
        'lines': sum(f['lines'] for f in files),
        'decls': decls,
        'compared': len(compared),
        'axioms': len(std),
        'main': len(MAIN_RESULTS),
        'main_cmp': main_cmp,
        'support': sum(k for _, k in SUPPORT_TIERS),
    }


# ---------------------------------------------------------------------------
# Style and the text audit
# ---------------------------------------------------------------------------


def configure_style():
    plt.rcParams.update({
        'font.family': 'sans-serif',
        'font.sans-serif': ['DejaVu Sans'],
        'mathtext.fontset': 'dejavusans',
        'font.size': 7.2,
        'axes.edgecolor': MUTED,
        'axes.linewidth': 0.7,
        'axes.labelcolor': INK,
        'axes.titlesize': 7.8,
        'axes.titleweight': 'bold',
        'axes.titlecolor': DARK_NAVY,
        'axes.labelsize': 7.4,
        'xtick.labelsize': 7.0,
        'ytick.labelsize': 7.0,
        'xtick.major.size': 2.5,
        'ytick.major.size': 2.5,
        'xtick.major.pad': 1.5,
        'ytick.major.pad': 1.5,
        'xtick.color': INK,
        'ytick.color': INK,
        'text.color': INK,
        'legend.fontsize': 7.0,
        'grid.color': '#D7E0E8',
        'grid.linewidth': 0.5,
        'grid.linestyle': '--',
        'savefig.facecolor': 'white',
        'figure.facecolor': 'white',
        'svg.hashsalt': 'sendov',
    })


def tidy(ax):
    ax.spines['top'].set_visible(False)
    ax.spines['right'].set_visible(False)


def visible_texts(fig):
    """Texts that are drawn: tick labels outside the view are skipped."""
    hidden = set()
    for ax in fig.axes:
        for axis in (ax.xaxis, ax.yaxis):
            drawn = set()
            if ax.axison:
                drawn = {id(t) for tick in axis._update_ticks()
                         for t in (tick.label1, tick.label2)}
            for tick in (axis.get_major_ticks() + axis.get_minor_ticks()):
                for t in (tick.label1, tick.label2):
                    if id(t) not in drawn:
                        hidden.add(id(t))
    out = []
    for t in fig.findobj(matplotlib.text.Text):
        if (t.get_visible() and t.get_text().strip()
                and id(t) not in hidden):
            out.append(t)
    return out


def audit_text(fig, min_pt, boxes=()):
    """Return a list of layout faults: small, clipped or overlapping text.

    `boxes` pairs a patch with the texts that must sit inside it.
    """
    fig.canvas.draw()
    rend = fig.canvas.get_renderer()
    fb = fig.bbox
    faults = []
    texts = visible_texts(fig)
    ext = {}
    for t in texts:
        if t.get_fontsize() < min_pt - 1e-9:
            faults.append(f'{t.get_text()!r}: {t.get_fontsize()} pt')
        bb = t.get_window_extent(rend)
        ext[id(t)] = bb
        if (bb.x0 < fb.x0 - 0.5 or bb.y0 < fb.y0 - 0.5
                or bb.x1 > fb.x1 + 0.5 or bb.y1 > fb.y1 + 0.5):
            faults.append(f'{t.get_text()!r}: clipped at figure edge')
    for s, t in itertools.combinations(texts, 2):
        a, b = ext[id(s)], ext[id(t)]
        w = min(a.x1, b.x1) - max(a.x0, b.x0)
        h = min(a.y1, b.y1) - max(a.y0, b.y0)
        if w > 1 and h > 1:
            faults.append(f'overlap: {s.get_text()!r} / {t.get_text()!r}')
    for patch, members in boxes:
        pb = patch.get_window_extent(rend)
        for t in members:
            bb = ext[id(t)]
            if (bb.x0 < pb.x0 or bb.x1 > pb.x1 or bb.y0 < pb.y0
                    or bb.y1 > pb.y1):
                faults.append(f'{t.get_text()!r}: outside its box')
    return faults


def save(fig, outpath, dpi, min_pt, boxes=()):
    faults = audit_text(fig, min_pt, boxes)
    fig.savefig(outpath, dpi=dpi, metadata={'Software': None})
    w_in, h_in = fig.get_size_inches()
    plt.close(fig)
    return {
        'inches': (float(w_in), float(h_in)),
        'min_pt': min_pt,
        'faults': faults,
    }


# ---------------------------------------------------------------------------
# Shared drawing helpers
# ---------------------------------------------------------------------------


def draw_unit_disk(ax, w, disk_fc, disk_ec, crit_color, sizes):
    """Unit circle, critical-point-free disk |z - a| < R, roots, critical
    points and the basepoint a of one witness."""
    root_s, star_s, crit_s = sizes
    th = np.linspace(0.0, 2.0 * np.pi, 361)
    ax.plot(np.cos(th), np.sin(th), color=NAVY, linewidth=0.9, zorder=2)
    a, r = float(w['a']), float(w['r_lo'])
    ax.add_patch(mpatches.Circle((a, 0.0), r, facecolor=disk_fc,
                                 edgecolor=disk_ec, linestyle='--',
                                 linewidth=0.8, alpha=0.7, zorder=1))
    others = [z for z in w['roots'] if abs(z - a) > 1e-6]
    ax.scatter([z.real for z in others], [z.imag for z in others],
               color=DARK_NAVY, s=root_s, linewidths=0, zorder=4)
    ax.scatter([a], [0.0], color=GREEN, marker='*', s=star_s,
               edgecolors=INK, linewidths=0.4, zorder=6)
    ax.scatter([float(x) for (x, _), _ in w['crit']],
               [float(y) for (_, y), _ in w['crit']], color=crit_color,
               marker='D', s=crit_s, edgecolors=INK, linewidths=0.4,
               zorder=5)
    ax.set_aspect('equal', 'box')


def label_multiplicities(ax, crit, color):
    """Write each critical point's multiplicity beside it; a real point
    flanked by a close conjugate pair is labelled on its right."""
    pts = [(float(x), float(y), m) for (x, y), m in crit]
    for x, y, m in pts:
        crowded = y == 0 and any(abs(x2 - x) < 0.1 and 0 < abs(y2) < 0.2
                                 for x2, y2, _ in pts)
        dx, ha = (0.09, 'left') if crowded else (-0.09, 'right')
        ax.text(x + dx, y, str(m), fontsize=7.0, ha=ha, va='center',
                color=color, fontweight='bold', zorder=7)


def upper_bound_points(ax, wits, size):
    lo = [w for w in wits if w['c_up'] < THREE_TENTHS]
    hi = [w for w in wits if w['c_up'] >= THREE_TENTHS]
    kw = dict(marker='v', edgecolors=INK, linewidths=0.4, zorder=6)
    h1 = ax.scatter([w['n'] for w in hi], [float(w['c_up']) for w in hi],
                    color=GOLD, s=size, **kw)
    h2 = ax.scatter([w['n'] for w in lo], [float(w['c_up']) for w in lo],
                    color=RED, s=size * 1.15, **kw)
    return h1, h2


def quartic_bar(ax, c4_hi, lw, size):
    ax.plot([4, 4], [float(C4_LOWER), float(c4_hi)], color=NAVY,
            linewidth=lw, solid_capstyle='butt', zorder=5)
    return ax.scatter([4], [float(C4_LOWER)], color=NAVY, marker='^',
                      s=size, edgecolors='white', linewidths=0.4, zorder=6)


# ---------------------------------------------------------------------------
# Unnumbered page-one banner
# ---------------------------------------------------------------------------


def make_hero_graphic(outpath, src, dpi):
    fs = HERO_MIN_PT
    fig = plt.figure(figsize=HERO_SIZE_IN)
    gs = fig.add_gridspec(1, 3, width_ratios=[1.30, 1.25, 0.80],
                          left=0.075, right=0.975, top=0.855, bottom=0.235,
                          wspace=0.40)
    ax_a, ax_b, ax_c = (fig.add_subplot(gs[0, i]) for i in range(3))
    by_n = src['by_n']
    c4_hi = by_n[4]['c_up']

    # (a) bounds on c_n for 2 <= n <= 30
    ax_a.axhline(0.30, color=RED, linewidth=0.9, zorder=2)
    ax_a.text(30.8, 0.302, '3/10', color=RED, fontsize=fs,
              fontweight='bold', ha='right', va='bottom')
    ax_a.scatter([2, 3], [0.5, 1 / 3], color=NAVY, s=18,
                 edgecolors='white', linewidths=0.4, zorder=5)
    quartic_bar(ax_a, c4_hi, 2.4, 26)
    upper_bound_points(ax_a, src['wits'], 22)
    ax_a.annotate(r'$c_4 \geq 31/100$', xy=(4.4, 0.33), xytext=(9.0, 0.47),
                  fontsize=fs, color=DARK_NAVY, va='center',
                  arrowprops=dict(arrowstyle='->', color=DARK_NAVY, lw=0.7))
    ax_a.annotate(r'$c_{30} < 3/10$', xy=(29.3, float(by_n[30]['c_up'])),
                  xytext=(12.0, 0.17), fontsize=fs, color=RED,
                  va='center',
                  arrowprops=dict(arrowstyle='->', color=RED, lw=0.7))
    ax_a.set_xlim(1.0, 31.5)
    ax_a.set_ylim(0.08, 0.56)
    ax_a.set_xticks([2, 10, 20, 30])
    ax_a.set_yticks([0.1, 0.3, 0.5])
    ax_a.set_xlabel('degree $n$', fontsize=fs, labelpad=1)
    ax_a.set_ylabel('$c_n$', fontsize=fs, labelpad=1)
    ax_a.set_title('(a) Bounds on $c_n$', fontsize=fs + 0.5, pad=3)

    # (b) certified lower bounds for c_4 (bars) against two reference
    # lines: Miller's 3/10 and the Theorem 1.8 two-channel ceiling, which
    # bounds what the polar and origin channels alone can prove and is
    # not itself a lower bound. The bottom row holds the line labels.
    rows = [
        ('Thm 1.3', C4_LOWER, NAVY),
        ('Prop 4.4', Fraction(1, 4), '#687684'),
        ('Prop 3.2', Fraction(src['companion'][0]['c_certified']),
         '#9BA7B4'),
        ('Thm 1.2', Fraction(1, 6), '#C4CDD6'),
    ]
    ceiling = two_channel_threshold(4)
    y = np.arange(len(rows))
    ax_b.barh(y, [float(v) for _, v, _ in rows],
              color=[c for _, _, c in rows], height=0.68, zorder=3)
    ax_b.axvline(0.30, color=RED, linestyle='--', linewidth=0.9, zorder=4)
    ax_b.axvline(float(ceiling), color=TEAL, linestyle=(0, (2.2, 1.3)),
                 linewidth=1.1, zorder=4)
    label_row = len(rows) + 0.02
    ax_b.text(0.307, label_row, '3/10', va='center', ha='left',
              fontsize=fs, color=RED, zorder=5)
    ax_b.text(float(ceiling) - 0.006, label_row,
              f'Thm 1.8 ceiling\n{ceiling.numerator}/{ceiling.denominator}',
              va='center', ha='right', fontsize=fs, color=TEAL,
              linespacing=1.0, zorder=5)
    for i, (_, v, _) in enumerate(rows):
        txt = f'{v.numerator}/{v.denominator}'
        if i == 0:
            ax_b.text(float(v) + 0.006, i, txt, va='center', ha='left',
                      fontsize=fs, color=DARK_NAVY, fontweight='bold',
                      zorder=5)
        else:
            ax_b.text(float(v) - 0.006, i, txt, va='center', ha='right',
                      fontsize=fs, color='white' if i < 2 else INK,
                      zorder=5)
    ax_b.set_yticks(y)
    ax_b.set_yticklabels([r for r, _, _ in rows], fontsize=fs)
    ax_b.set_ylim(len(rows) + 0.72, -0.55)
    ax_b.set_xlim(0.0, 0.43)
    ax_b.set_xticks([0.0, 0.1, 0.2, 0.3])
    ax_b.set_xticklabels(['0', '0.1', '0.2', '0.3'])
    ax_b.set_xlabel('lower bounds for $c_4$ (bars)', fontsize=fs,
                    labelpad=1)
    ax_b.set_title('(b) Routes to $c_4$', fontsize=fs + 0.5, pad=3)
    ax_b.grid(axis='x', zorder=0)

    # (c) the certified n = 30 witness
    w30 = by_n[30]
    draw_unit_disk(ax_c, w30, RED_BG, RED, GOLD, (6, 40, 14))
    ax_c.set_xlim(-1.08, 1.08)
    ax_c.set_ylim(-1.08, 1.08)
    ax_c.set_xticks([])
    ax_c.set_yticks([])
    ax_c.set_xlabel('no critical point in\n'
                    f'$|z - a| < {dec(w30["r_lo"], 3, up=False)}$',
                    fontsize=fs, labelpad=2, linespacing=1.1)
    ax_c.set_title('(c) $n = 30$ witness', fontsize=fs + 0.5, pad=3)

    for ax in (ax_a, ax_b, ax_c):
        tidy(ax)
        ax.tick_params(labelsize=fs, pad=1.2, length=2.0)
    ax_c.spines[['left', 'bottom']].set_visible(False)
    ax_a.grid(True, zorder=0)
    return save(fig, outpath, dpi, HERO_MIN_PT)


# ---------------------------------------------------------------------------
# Figure 1: proof architecture and claim ledger
# ---------------------------------------------------------------------------

BOX_BODY_PT = 7.2
BOX_TITLE_PT = 7.6
LINE_IN = BOX_BODY_PT * 1.36 / 72.0
TITLE_IN = BOX_TITLE_PT * 1.55 / 72.0
PAD_IN = 0.07


CHIP_IN = 0.17  # height of one ledger chip row or bar


def box_height(lines, extra=0.0):
    return 2 * PAD_IN + TITLE_IN + len(lines) * LINE_IN + extra


def draw_card(ax, x, top, w, card):
    """Rounded card whose height fits its lines.

    A line that is a callable is a drawing hook: it receives
    (ax, x, y, w) at the current baseline, draws, and returns the height
    it used and the texts it made.
    """
    title, lines, fc, ec, tc = card
    hooks = [ln for ln in lines if callable(ln)]
    text_lines = [ln for ln in lines if not callable(ln)]
    h = box_height(text_lines, sum(ln.height for ln in hooks))
    patch = mpatches.FancyBboxPatch(
        (x, top - h), w, h, boxstyle='round,pad=0,rounding_size=0.06',
        facecolor=fc, edgecolor=ec, linewidth=0.9, zorder=3)
    ax.add_patch(patch)
    texts = [ax.text(x + 0.07, top - PAD_IN, title, fontsize=BOX_TITLE_PT,
                     fontweight='bold', color=tc, va='top', ha='left',
                     zorder=4)]
    y = top - PAD_IN - TITLE_IN
    for line in lines:
        if callable(line):
            used, made = line(ax, x + 0.07, y, w - 0.14)
            texts += made
            y -= used
            continue
        indent = 0.10 if line.startswith('  ') else 0.0
        texts.append(ax.text(x + 0.07 + indent, y, line.strip(),
                             fontsize=BOX_BODY_PT, color=INK, va='top',
                             ha='left', zorder=4))
        y -= LINE_IN
    return patch, texts, (x, top - h, w, h)


def chip_rows(labels, compared, per_row):
    """Drawing hook: one chip per main result, filled when compared."""

    def hook(ax, x, y, w):
        made = []
        cw = w / per_row
        for i, lab in enumerate(labels):
            r, c = divmod(i, per_row)
            cx, cy = x + c * cw, y - r * CHIP_IN - 0.03
            on = lab in compared
            chip = ax.add_patch(mpatches.FancyBboxPatch(
                (cx + 0.015, cy - CHIP_IN + 0.035), cw - 0.03,
                CHIP_IN - 0.035, boxstyle='round,pad=0,rounding_size=0.03',
                facecolor=GREEN if on else 'white', edgecolor=GREEN,
                linewidth=0.8, zorder=4))
            made.append(ax.text(cx + cw / 2, cy - CHIP_IN / 2 + 0.0175,
                                lab, fontsize=BOX_BODY_PT, ha='center',
                                va='center', zorder=5,
                                color='white' if on else GREEN,
                                fontweight='bold'))
            hook.pairs.append((chip, [made[-1]]))
        return hook.height, made

    hook.pairs = []  # (chip, [label]) for the layout audit

    hook.height = -(-len(labels) // per_row) * CHIP_IN + 0.06
    return hook


def stacked_bar(parts):
    """Drawing hook: one bar split in proportion to (count, color) parts."""
    parts = [(k, fc, tc) for k, fc, tc in parts if k > 0]

    def hook(ax, x, y, w):
        total = sum(k for k, _, _ in parts)
        made, cx = [], x
        for k, fc, tc in parts:
            sw = w * k / total
            ax.add_patch(mpatches.Rectangle(
                (cx, y - CHIP_IN + 0.005), sw, CHIP_IN - 0.035, facecolor=fc,
                edgecolor='white', linewidth=0.8, zorder=4))
            made.append(ax.text(cx + sw / 2, y - CHIP_IN / 2 - 0.0125,
                                str(k), fontsize=BOX_BODY_PT, ha='center',
                                va='center', color=tc, fontweight='bold',
                                zorder=5))
            cx += sw
        return hook.height, made

    hook.height = CHIP_IN + 0.03
    return hook


def arrow(ax, x0, y0, x1, y1, color):
    ax.annotate('', xy=(x1, y1), xytext=(x0, y0), zorder=5,
                arrowprops=dict(arrowstyle='-|>,head_width=0.15,'
                                'head_length=0.25', color=color, lw=0.9,
                                shrinkA=0, shrinkB=0))


def architecture_columns(src):
    lean = src['lean']
    by_n = src['by_n']
    c4_hi = by_n[4]['c_up']
    n_wit = len(src['wits']) + 1
    below_third = [w['n'] for w in src['wits'] if w['c_up'] < ONE_THIRD]
    labels = [lab for lab, _ in MAIN_RESULTS]
    compared = {lab for lab, name in MAIN_RESULTS if name is not None}
    uncmp = [lab for lab in labels if lab not in compared]
    tiers = dict((t, k) for t, k in SUPPORT_TIERS)
    col1 = [
        ('Problem', [
            'p(z) = (z − a)∏(z − zₖ),  |zₖ| ≤ 1',
            'a ∈ [0, 1],  n = deg p',
            'd(p, a) = min |w − a| over p′(w) = 0',
            'rₙ(a) = sup d(p, a) over such p',
            'cₙ = inf (1 − rₙ(a)) / (a(1 − a))',
        ], TINT, NAVY, DARK_NAVY),
        ('Prior work (cited)', [
            'Qualitative Sendov and',
            'Phelps–Rodriguez:',
            '  Mazur and Tao (2026)',
            'Borcea 2-variance:',
            '  Bouthat–Fallat; Zhang (2026)',
            'Miller (2004): conjectured cₙ ≥ 3/10',
            'Miller (2005): a → 1⁻ bound c₄ ≤ 1/3',
            'Rahman (1972); Miller (2025):',
            '  c₂ = 1/2, c₃ = 1/3, real quartic 1/3,',
            '  and numerical examples below 3/10',
        ], PANEL, RULE, MUTED),
        ('Open', [
            'exact c₄ in [31/100, 1/3]',
            'explicit inf cₙ > 0 (Borrego-Morell',
            '  2026: non-explicit, unchecked)',
            'No human mathematician has',
            '  yet refereed the proof.',
        ], PANEL, MUTED, DARK_NAVY),
    ]
    col2 = [
        ('A. Polar and origin channels', [
            'Lemmas 2.2–2.4',
            'Thm 1.1: c₃ = 1/3',
            'Thm 1.2: 1/6 admissible for n = 4',
            'Thm 1.12: window a ≤ 1/n at c = 1/2',
            'Thm 1.13: a ≤ ⌊log₃(n/2)⌋/(2n)',
        ], TINT, SLATE, DARK_NAVY),
        ('B. Golden-Quartic and Cohn SC2', [
            'Lemmas 2.6–2.8; Prop 2.9',
            f'Thm 1.3: 31/100 ≤ c₄ ≤ {c4_hi}',
            f'  {len(src["pieces"])} pieces, {src["q4_checks"]} '
            'Bernstein checks',
            '  above the two-channel ceiling',
            f'  {two_channel_threshold(4)} at n = 4',
        ], AMBER_BG, GOLD, DARK_GOLD),
        ('C. Schur–Cohn witnesses over ℤ[i]', [
            f'Prop 3.1; {n_wit} certified witnesses',
            f'Thm 1.4: c₅ ≤ {dec(by_n[5]["c_up"], 4, up=True)} < 1/3'
            f' ({len(below_third)} degrees)',
            'Thm 1.5: c₂₅, c₃₀ < 3/10',
            'Thm 1.6: separation chain',
            'Thm 1.7: nonreal witness, n = 12',
        ], RED_BG, RED, RED),
        ('D. Structural barriers', [
            'Thm 1.8: two-channel ceiling < 3/(2n)',
            'Thm 1.9: Gauss–Lucas redundancy',
            'Thm 1.10: SC2 slope (3c − 1)n',
            'Thm 1.11: Borcea 2-variance cap 1/n',
            'Props 4.1, 4.2, 4.4, 4.5; Cor 4.3',
        ], GREEN_BG, TEAL, GREEN),
    ]
    col3 = [
        ('Lean 4 library SendovGap', [
            f'{lean["verify_files"]} Verify + 1 Sanity '
            f'({fmt_int(lean["lines"])} lines)',
            f'{lean["decls"]}/{lean["decls"]} Verify decls; 90 Sanity',
            f'{lean["compared"]} compared theorems',
            '0 sorry, 0 native_decide',
            f'{lean["axioms"]} standard axioms only',
        ], GREEN_BG, GREEN, GREEN),
        ('Thm 1.6 in the kernel', [
            f'c₃₀ ≤ {by_n[30]["c_up"]} < {by_n[25]["c_up"]}',
            '  < 3/10 < 31/100 ≤ c₄',
        ], RED_BG, RED, RED),
        ('Claim ledger', [
            f'{lean["main"]} main results, all in Lean 4:',
            chip_rows(labels, compared, 5),
            (f'all {lean["main_cmp"]} filled: comparator-restated'
             if not uncmp else f'filled: compared ({lean["main_cmp"]})'),
            ('7 of 8 abstract claims compared,'
             if not uncmp else f'outlined: not compared ({len(uncmp)})'),
            '  Prop 3.3 (Miller) cited',
            f'{lean["support"]} supporting statements:',
            stacked_bar([(tiers['Lean'] - 1, '#7FB89A', INK),
                         (1, '#E8C872', INK),
                         (tiers['cited'], '#C9CED6', INK)]),
            f'{tiers["Lean"] - 1} of {lean["support"]} in full in Lean 4;',
            '  Prop 4.4 given Borcea\'s bound;',
            '  Prop 3.3 cited, outside Lean',
        ], AMBER_BG, GOLD, DARK_GOLD),
    ]
    return col1, col2, col3


def card_height(card):
    lines = card[1]
    extra = sum(ln.height for ln in lines if callable(ln))
    return box_height([ln for ln in lines if not callable(ln)], extra)


def stack(cards, gap):
    return sum(card_height(c) for c in cards) + gap * (len(cards) - 1)


def make_discovery_architecture(outpath, src, dpi):
    cols = architecture_columns(src)
    widths = (2.02, 2.38, 2.06)
    gap_x, gap_y, margin = 0.20, 0.10, 0.03
    total_w = sum(widths) + 2 * gap_x + 2 * margin
    height = max(stack(c, gap_y) for c in cols) + 2 * margin
    fig = plt.figure(figsize=(FULL_WIDTH_IN, height))
    ax = fig.add_axes([0, 0, 1, 1])
    ax.set_xlim(0, FULL_WIDTH_IN)
    ax.set_ylim(0, height)
    ax.axis('off')
    x = margin + (FULL_WIDTH_IN - total_w) / 2
    boxes, geom = [], []
    for cards, w in zip(cols, widths):
        free = height - 2 * margin - stack(cards, gap_y)
        g = gap_y + free / max(len(cards) - 1, 1)
        top = height - margin
        col_geom = []
        for card in cards:
            patch, texts, rect = draw_card(ax, x, top, w, card)
            boxes.append((patch, texts))
            col_geom.append(rect)
            top -= rect[3] + g
        geom.append(col_geom)
        x += w + gap_x

    for cards in cols:
        for card in cards:
            for line in card[1]:
                boxes += getattr(line, 'pairs', [])

    def mid(rect):
        return rect[1] + rect[3] / 2

    # Orthogonal buses: Problem -> every channel -> Lean card and ledger
    prob, chans, lean_card, ledger = geom[0][0], geom[1], geom[2][0], \
        geom[2][2]
    bus1 = chans[0][0] - gap_x / 2
    ax.plot([prob[0] + prob[2], bus1, bus1],
            [mid(prob), mid(prob), mid(chans[-1])], color=MUTED, lw=0.9,
            zorder=2, solid_joinstyle='miter')
    for ch in chans:
        arrow(ax, bus1, mid(ch), ch[0] - 0.01, mid(ch), MUTED)
    bus2 = lean_card[0] - gap_x / 2
    ys = [mid(ch) for ch in chans] + [mid(lean_card), mid(ledger)]
    ax.plot([bus2, bus2], [min(ys), max(ys)], color=MUTED, lw=0.9, zorder=2)
    for ch in chans:
        ax.plot([ch[0] + ch[2], bus2], [mid(ch), mid(ch)], color=MUTED,
                lw=0.9, zorder=2)
    for target in (lean_card, ledger):
        arrow(ax, bus2, mid(target), target[0] - 0.01, mid(target), MUTED)
    return save(fig, outpath, dpi, BODY_MIN_PT, boxes)


# ---------------------------------------------------------------------------
# Figure 2: the 12-piece certificate for c_4 >= 31/100
# ---------------------------------------------------------------------------

KIND_STYLE = {
    'polar_only': (NAVY, 'Piece 1: polar'),
    'polar_origin': (GREEN, 'Pieces 2–4: origin'),
    'polar_golden': (DARK_GOLD, 'Pieces 5–12: golden'),
}


def piece_label(pieces, kind):
    idx = [i for i, p in enumerate(pieces, 1) if p['kind'] == kind]
    span = f'{idx[0]}' if len(idx) == 1 else f'{idx[0]}–{idx[-1]}'
    noun = 'Piece' if len(idx) == 1 else 'Pieces'
    text = KIND_STYLE[kind][1].split(': ', 1)[1]
    return f'{noun} {span}: {text}'


# Bernstein checks with a zero minimum. Both are Piece-12 slope
# coefficients that QuarticCert.lean tests with `nonnegOn`, not `posOn`
# (`slopeQ.2.1.scale (-1)` and `slopeQ.2.2.scale (-1)`); data/ records
# only the plotted margin minima, so this count is a constant here.
Q4_ZERO_MIN_CHECKS = 2

# Gauss-Legendre rule on [0, 1] for the degree-4 polar integral. On the
# plotted range P_R(t, x) >= a^2 > 0.7, so the integrand is smooth and 32
# nodes reach double precision.
_GL_T, _GL_W = np.polynomial.legendre.leggauss(32)
_GL_T, _GL_W = 0.5 * (_GL_T + 1.0), 0.5 * _GL_W


def polar_slack(c, eps, d):
    """int_0^1 P_R(t, x)^{3/2} dt - 1 at n = 4 (eq:polar with m = 3),
    at a = 1 - eps, x = 1 - d and R = 1 - c a (1 - a)."""
    a, x = 1.0 - eps, 1.0 - d
    s1 = (1.0 - a * a) / (1.0 - c * a * eps)
    a, s1, x = (np.expand_dims(v, -1) for v in np.broadcast_arrays(a, s1, x))
    quad = a * a + 2.0 * a * s1 * x * _GL_T + s1 * s1 * _GL_T**2
    return (quad**1.5 * _GL_W).sum(-1) - 1.0


def origin_slack(c, eps, d):
    """sqrt(w) - rho of Proposition 2.9: the slack of the n = 4 origin
    inequality (eq:origin-raw) with |J| = 1 and |mu_1| = 1."""
    a, x = 1.0 - eps, 1.0 - d
    r = 1.0 - c * a * eps
    big_a, big_b = 3.0 * a * a + 1.0, a * (4.0 * r - 3.0 / r)
    w = big_a**2 - 2.0 * big_a * big_b * x + big_b**2
    at = a / r
    rho = 4.0 * r**3 - 12.0 * r * a * a * (0.5 - 2.0 / 3.0 * at * x
                                           + 0.25 * at * at)
    return np.sqrt(w) - rho


def channel_boundary(slack, c, eps, d_hi, rising):
    """Bisect for the d where `slack` changes sign on [0, d_hi], per eps.

    `rising` slacks hold for d above the boundary (origin), the others
    below it (polar). A slack of one sign throughout gives 0 or d_hi.
    """
    lo, hi = np.zeros_like(eps), np.full_like(eps, d_hi)
    for _ in range(60):
        mid = 0.5 * (lo + hi)
        ok = slack(c, eps, mid) >= 0.0
        above = ok if rising else ~ok
        hi, lo = np.where(above, mid, hi), np.where(above, lo, mid)
    return 0.5 * (lo + hi)


def two_channel_set(c, eps, d_hi):
    """Boundaries (d_orig, d_pol) of the finite-eps set where the polar
    and origin inequalities both hold: d_orig <= d <= d_pol.

    Bisection needs the polar slack nonincreasing and the origin slack
    nondecreasing in d; a grid check returns any failure as a fault.
    """
    d_orig = channel_boundary(origin_slack, c, eps, d_hi, rising=True)
    d_pol = channel_boundary(polar_slack, c, eps, d_hi, rising=False)
    grid = np.linspace(0.0, d_hi, 241)[:, None]
    faults = []
    if np.any(np.diff(polar_slack(c, eps[None, :], grid), axis=0) > 0):
        faults.append('polar slack not monotone in d')
    if np.any(np.diff(origin_slack(c, eps[None, :], grid), axis=0) < 0):
        faults.append('origin slack not monotone in d')
    return d_orig, d_pol, faults


def golden_cut_gap(pieces, eps, d_pol):
    """Largest ratio d_pol(eps) / d_i(1 - eps) over the golden pieces;
    below 1 means the polar boundary stays under every golden cut. Both
    vanish as eps -> 0 on Piece 12, so a difference would hide the
    margin."""
    a = 1.0 - eps
    gap = -np.inf
    for p in pieces:
        if p['kind'] != 'polar_golden':
            continue
        lo, hi = float(Fraction(p['a_lo'])), float(Fraction(p['a_hi']))
        on = (a >= lo) & (a <= hi)
        cut = 1.0 - (float(Fraction(p['x0']))
                     + float(Fraction(p['x1'])) * a[on])
        if on.any():
            gap = max(gap, float(np.max(d_pol[on] / cut)))
    return gap


def check_two_channel_set(c, pieces, defeat, eps, d_orig, d_pol):
    """Receipt lines and faults for the panel (b) shading at constant c."""
    notes, faults = [], []
    open_ = d_pol > d_orig
    if not open_[0]:
        faults.append('two-channel set empty at the smallest eps')
    if not open_.all() and open_[np.argmin(open_):].any():
        faults.append('two-channel set reopens after it closes')
    lo_e, hi_e = eps[0], eps[np.argmin(open_)] if not open_.all() else 1.0
    for _ in range(60):
        mid = np.array([0.5 * (lo_e + hi_e)])
        d_o, d_p, _ = two_channel_set(c, mid, 0.06)
        lo_e, hi_e = (mid[0], hi_e) if d_p[0] > d_o[0] else (lo_e, mid[0])
    notes.append(f'panel (b) at c = {C4_LOWER}: sampled numerical crossing '
                 f'near eps ~= {lo_e:.5f} on [{eps[0]:g}, {eps[-1]:g}] '
                 f'(nonempty on sampled grid below crossing, empty above)')
    ref_e, ref_d = 0.1, 0.1 * 0.14
    ref_pol = float(polar_slack(c, ref_e, ref_d)) + 1.0
    ref_org = float(origin_slack(c, ref_e, ref_d))
    inside = ref_pol >= 1.0 and ref_org >= 0.0
    notes.append(f'referee point (eps, d) = (1/10, 7/500): polar integral '
                 f'{ref_pol:.12f}, origin slack {ref_org:.6f}, '
                 f'{"INSIDE" if inside else "outside"} the shaded set')
    if inside:
        faults.append('referee point (1/10, 7/500) lies in the shaded set')
    w_e = 1.0 - float(Fraction(defeat['a']))
    w_d = 1.0 - float(Fraction(defeat['x_tilde']))
    w_pol = float(polar_slack(c, w_e, w_d))
    w_org = float(origin_slack(c, w_e, w_d))
    w_in = w_pol >= 0.0 and w_org >= 0.0
    notes.append(f'Prop 2.9 witness (a, x) = ({defeat["a"]}, '
                 f'{defeat["x_tilde"]}): polar integral - 1 = {w_pol:.4e}, '
                 f'origin slack {w_org:.4e}, '
                 f'{"inside" if w_in else "OUTSIDE"}')
    if not w_in:
        faults.append('Prop 2.9 witness lies outside the shaded set')
    gap = golden_cut_gap(pieces, eps[open_], d_pol[open_])
    notes.append('shaded set below every golden cut d_i(a) on Pieces '
                 f'5-12: max d_pol / d_i = {gap:.5f}')
    if gap >= 1.0:
        faults.append('shaded set reaches a golden cut')
    return notes, faults


def make_quartic_certificate(outpath, src, dpi):
    c4 = float(C4_LOWER)
    pieces = src['pieces']
    fig = plt.figure(figsize=(FULL_WIDTH_IN, 2.55))
    gs = fig.add_gridspec(1, 3, width_ratios=[1.0, 1.0, 1.0], left=0.075,
                          right=0.99, top=0.91, bottom=0.165, wspace=0.36)
    ax1, ax2, ax3 = (fig.add_subplot(gs[0, i]) for i in range(3))

    # (a) separating cuts over the whole range of a
    a_full = np.linspace(0.02, 0.999, 400)
    r_full = 1.0 - c4 * a_full * (1.0 - a_full)
    xt_gl = (r_full**2 + a_full**2 - 1.0) / (2.0 * a_full * r_full)
    seen = set()
    for p in pieces:
        xs = np.array([float(Fraction(p['a_lo'])), float(Fraction(p['a_hi']))])
        ys = float(Fraction(p['x0'])) + float(Fraction(p['x1'])) * xs
        color = KIND_STYLE[p['kind']][0]
        label = None
        if p['kind'] not in seen:
            seen.add(p['kind'])
            label = piece_label(pieces, p['kind'])
        ax1.plot(xs, ys, color=color, linewidth=1.8, zorder=4, label=label)
        ax1.scatter([xs[0]], [ys[0]], color=color, s=7, zorder=5)
    ax1.plot(a_full, xt_gl, color=RED, linestyle=':', linewidth=1.1,
             zorder=3, label=r'Gauss–Lucas cut $\tilde{x}_{\mathrm{GL}}$')
    ax1.set_xlim(0.0, 1.0)
    ax1.set_ylim(-0.35, 1.12)
    ax1.set_xlabel('root $a$', labelpad=1)
    ax1.set_ylabel(r'cut $\tilde{x}_i(a)$', labelpad=1)
    ax1.set_title('(a) 12 pieces at $c = 31/100$', pad=4)
    ax1.legend(loc='center left', bbox_to_anchor=(0.0, 0.64), frameon=True,
               facecolor='white', edgecolor=RULE, borderpad=0.3,
               handlelength=1.3,
               labelspacing=0.25, borderaxespad=0.2, framealpha=1.0)

    # (b) boundary zoom: the finite-eps two-channel set against the
    # golden cuts. The rays are the eps -> 0 limiting slopes of
    # Proposition 4.1 used in Proposition 4.2. Shading marks the region
    # where both inequalities hold.
    eps = np.linspace(1e-4, 0.142, 400)
    d_orig, d_pol, faults = two_channel_set(C4_LOWER_F, eps, 0.06)
    notes, more = check_two_channel_set(C4_LOWER_F, pieces, src['defeat'],
                                        eps, d_orig, d_pol)
    faults += more
    sp, so = xi_pol(4, C4_LOWER), xi_orig(4, C4_LOWER)
    ax2.fill_between(eps, d_orig, d_pol, where=d_pol > d_orig,
                     color=RED_BG, edgecolor=RED, linewidth=0.5, zorder=1,
                     interpolate=True, label='2-channel set (numerical)')
    ray = np.linspace(0.0, 0.142, 2)
    ax2.plot(ray, float(sp) * ray, color=NAVY, linestyle='--',
             linewidth=0.9, label=f'polar limit slope {sp}')
    ax2.plot(ray, float(so) * ray, color=RED, linestyle='-.',
             linewidth=0.9, label=f'origin limit slope {so}')
    first = True
    for p in pieces:
        if p['kind'] != 'polar_golden':
            continue
        a_seg = np.array([float(Fraction(p['a_lo'])),
                          float(Fraction(p['a_hi']))])
        d_seg = 1.0 - (float(Fraction(p['x0']))
                       + float(Fraction(p['x1'])) * a_seg)
        ax2.plot(1.0 - a_seg, d_seg, color=DARK_GOLD, linewidth=1.8,
                 zorder=5,
                 label=r'golden cuts $1-\tilde{x}_i$' if first else None)
        ax2.scatter(1.0 - a_seg, d_seg, color=DARK_GOLD, s=7, zorder=6)
        first = False
    dw = src['defeat']
    de = 1.0 - float(Fraction(dw['a']))
    dd = 1.0 - float(Fraction(dw['x_tilde']))
    ax2.scatter([de], [dd], color=RED, marker='X', s=26, zorder=7,
                label='Prop 2.9 witness (exact)')
    ax2.set_xlim(-0.004, 0.142)
    ax2.set_ylim(-0.001, 0.039)
    ax2.set_xticks([0.0, 0.05, 0.10])
    ax2.set_xlabel(r'$\varepsilon = 1 - a$', labelpad=1)
    ax2.set_ylabel(r'$d = 1 - \tilde{x}$', labelpad=1)
    ax2.set_title('(b) Boundary zoom, $a$ near 1', pad=4)
    ax2.legend(loc='upper left', frameon=True, facecolor='white',
               edgecolor=RULE, borderpad=0.3, handlelength=1.3,
               labelspacing=0.25, borderaxespad=0.2, framealpha=1.0)

    # (c) minimum Bernstein coefficient of each check, per piece
    mins = src['piece_mins']
    series = (
        ('min_polar_bernstein', 'polar', NAVY, 'o', 3.4),
        ('min_origin_bernstein', 'origin', GREEN, 's', 3.4),
        ('min_case1_bernstein', 'golden case 1', GOLD, '^', 3.8),
        ('min_case2_bernstein', 'golden case 2', RED, 'D', 3.0),
    )
    for key, label, color, marker, ms in series:
        xs = [i for i, p in enumerate(mins, 1) if key in p]
        ys = [float(Fraction(mins[i - 1][key])) for i in xs]
        if min(Fraction(mins[i - 1][key]) for i in xs) <= 0:
            raise ValueError(f'nonpositive Bernstein minimum in {key}')
        ax3.semilogy(xs, ys, color=color, marker=marker, markersize=ms,
                     linewidth=0.9, label=label, zorder=5)
    ax3.set_xlim(0.4, 12.6)
    ax3.set_ylim(3e-7, 40.0)
    ax3.set_xticks([1, 4, 8, 12])
    ax3.set_xlabel('piece', labelpad=1)
    ax3.set_ylabel('min. Bernstein coefficient', labelpad=1)
    checks = src['q4_checks']
    ax3.set_title(f'(c) Minima: {checks - Q4_ZERO_MIN_CHECKS} of {checks} '
                  '> 0', pad=4)
    ax3.text(0.03, 0.03, f'{Q4_ZERO_MIN_CHECKS} zero minima (not plotted):\n'
             'Piece 12 slope coefficients,\nchecked as ≥ 0',
             transform=ax3.transAxes, ha='left', va='bottom', fontsize=7.0,
             color=MUTED, linespacing=1.1, zorder=6)
    ax3.legend(loc='upper right', frameon=True, facecolor='white',
               edgecolor=RULE, borderpad=0.3, handlelength=1.3,
               labelspacing=0.25, borderaxespad=0.2, ncol=2,
               columnspacing=0.6, framealpha=1.0)

    for ax in (ax1, ax2, ax3):
        tidy(ax)
        ax.grid(True, which='major', zorder=0)
    out = save(fig, outpath, dpi, BODY_MIN_PT)
    out['faults'] += faults
    out['notes'] = notes
    return out


# ---------------------------------------------------------------------------
# Figure 3: landscape, two witnesses and the centre windows
# ---------------------------------------------------------------------------


def make_schur_cohn_witnesses(outpath, src, dpi):
    by_n, nc12 = src['by_n'], src['nc12']
    c4_hi = by_n[4]['c_up']
    fig = plt.figure(figsize=(FULL_WIDTH_IN, 5.0))
    top = fig.add_gridspec(1, 1, left=0.075, right=0.655, top=0.955,
                           bottom=0.615)
    bot = fig.add_gridspec(1, 3, left=0.075, right=0.99, top=0.47,
                           bottom=0.155, wspace=0.42)
    ax_a = fig.add_subplot(top[0, 0])
    ax_b, ax_c, ax_d = (fig.add_subplot(bot[0, i]) for i in range(3))

    # (a) certified landscape for 2 <= n <= 30
    ns = np.arange(3, 31)
    h = {}
    h['inv'], = ax_a.plot(ns, 1.0 / ns, color='#7D8B99', linestyle=':',
                          linewidth=1.1, zorder=2)
    h['2ch'], = ax_a.plot(ns, [float(two_channel_threshold(int(n)))
                               for n in ns], color=TEAL, linestyle='--',
                          linewidth=1.1, zorder=2)
    ax_a.axhline(1 / 3, color=SLATE, linestyle='-.', linewidth=0.9, zorder=1)
    h['310'] = ax_a.axhline(0.30, color=RED, linewidth=1.0, zorder=2)
    ax_a.text(22.5, 1 / 3 + 0.005, '1/3', color=SLATE, ha='center',
              va='bottom', fontsize=7.0)
    ax_a.text(22.5, 0.295, '3/10', color=RED, ha='center', va='top',
              fontsize=7.0)
    h['exact'] = ax_a.scatter([2, 3], [0.5, 1 / 3], color=NAVY, s=26,
                              edgecolors='white', linewidths=0.5, zorder=5)
    h['c4'] = quartic_bar(ax_a, c4_hi, 2.6, 30)
    h['up'], h['up310'] = upper_bound_points(ax_a, src['wits'], 26)
    h['qi'] = ax_a.scatter([12], [float(nc12['c_up'])], color=PURPLE,
                           marker='s', s=24, edgecolors='white',
                           linewidths=0.5, zorder=6)
    comp = [r for r in src['companion'] if r['deg'] <= 30]
    h['py'] = ax_a.scatter([r['deg'] for r in comp],
                           [float(Fraction(r['c_certified'])) for r in comp],
                           facecolors='white', edgecolors=MUTED, marker='o',
                           s=12, linewidths=0.7, zorder=4)
    ax_a.set_xlim(1.0, 31.5)
    ax_a.set_ylim(0.0, 0.56)
    ax_a.set_xticks([2, 5, 10, 15, 20, 25, 30])
    ax_a.set_xlabel('degree $n$', labelpad=1)
    ax_a.set_ylabel('$c_n$', labelpad=1)
    ax_a.set_title('(a) Certified bounds on $c_n$, $2 \\leq n \\leq 30$',
                   pad=4)
    ax_a.grid(True, zorder=0)
    entries = [
        (h['exact'], '$c_2 = 1/2$ (Miller); $c_3 = 1/3$ (Thm 1.1)'),
        (h['c4'], 'Thm 1.3: $31/100 \\leq c_4 \\leq '
         f'{dec(c4_hi, 4, up=True)}$'),
        (h['up'], 'Thms 1.4–1.6: upper bounds'),
        (h['up310'], 'upper bounds below 3/10 (Thm 1.5)'),
        (h['qi'], 'Thm 1.7: nonreal witness, $n = 12$'),
        (h['py'], 'Prop 3.2: lower bounds (Python)'),
        (h['2ch'], 'Thm 1.8: two-channel ceiling'),
        (h['inv'], '$1/n$: Prop 4.4 and Thm 1.11 cap'),
        (h['310'], "Miller's conjectured 3/10"),
    ]
    ax_a.legend([e[0] for e in entries], [e[1] for e in entries],
                loc='center left', bbox_to_anchor=(1.02, 0.5),
                frameon=False, borderaxespad=0.0, handlelength=1.6,
                labelspacing=0.42)

    # (b), (c) the two witnesses in the complex plane
    for ax, w, fc, ec, cc, title in (
            (ax_b, nc12, AMBER_BG, PURPLE, PURPLE,
             '(b) Nonreal witness, $n = 12$'),
            (ax_c, by_n[30], RED_BG, RED, GOLD,
             '(c) Witness, $n = 30$')):
        draw_unit_disk(ax, w, fc, ec, cc, (9, 60, 22))
        ax.axhline(0, color='#CBD5E0', linewidth=0.5, zorder=0)
        ax.axvline(0, color='#CBD5E0', linewidth=0.5, zorder=0)
        ax.set_xlim(-1.15, 1.15)
        ax.set_ylim(-1.45, 1.15)
        ax.set_xticks([-1, 0, 1])
        ax.set_yticks([-1, 0, 1])
        ax.set_xlabel(r'$\mathrm{Re}\,z$', labelpad=1)
        ax.set_ylabel(r'$\mathrm{Im}\,z$', labelpad=0)
        ax.set_title(title, pad=4)
        ax.text(0.0, -1.43, f'$c_{{{w["n"]}}} \\leq '
                f'{dec(w["c_up"], 4, up=True)}$', fontsize=7.0, ha='center',
                va='bottom', color=INK)
        label_multiplicities(ax, w['crit'],
                             DARK_GOLD if cc == GOLD else cc)
    # shared key for (b) and (c)
    key = [
        plt.Line2D([], [], color=NAVY, linewidth=0.9, label='$|z| = 1$'),
        plt.Line2D([], [], color=DARK_NAVY, marker='o', linestyle='',
                   markersize=3, label='roots'),
        plt.Line2D([], [], color=GREEN, marker='*', linestyle='',
                   markersize=7, markeredgecolor=INK,
                   markeredgewidth=0.4, label='root $a$'),
        plt.Line2D([], [], color=GOLD, marker='D', linestyle='',
                   markersize=4, markeredgecolor=INK,
                   markeredgewidth=0.4,
                   label='critical points (multiplicity)'),
        mpatches.Patch(facecolor=RED_BG, edgecolor=RED, linestyle='--',
                       label='$|z - a| < R$: no critical point'),
    ]
    fig.legend(handles=key, loc='lower left', ncol=3,
               bbox_to_anchor=(0.06, 0.0), frameon=False,
               handlelength=1.4, columnspacing=1.0, labelspacing=0.3)

    # (d) centre windows at c = 1/2 (Theorems 1.12 and 1.13)
    nw = np.arange(6, 520)
    ks = np.array([log3_floor_half(int(n)) for n in nw])
    ax_d.loglog(nw, 1.0 / nw, color=TEAL, linestyle='--', linewidth=1.1,
                label=r'Thm 1.12: $1/n$', zorder=3)
    ax_d.loglog(nw, ks / (2.0 * nw), color=NAVY, linewidth=1.4,
                label=r'Thm 1.13: $\lfloor\log_3(n/2)\rfloor/(2n)$', zorder=4)
    rows = src['windows']
    for r in rows:
        if Fraction(r['window_right_endpoint']) != Fraction(
                log3_floor_half(r['n']), 2 * r['n']):
            raise ValueError(f'window endpoint mismatch at n = {r["n"]}')
    ax_d.scatter([r['n'] for r in rows],
                 [float(Fraction(r['window_right_endpoint'])) for r in rows],
                 color=GOLD, s=18, edgecolors=DARK_NAVY, linewidths=0.6,
                 zorder=5, label='$n = 2\\cdot 3^k$')
    last = rows[-1]
    end = Fraction(last['window_right_endpoint'])
    ax_d.annotate(f'$n = {last["n"]}$: {end}', xy=(last['n'], float(end)),
                  xytext=(230, 0.07), fontsize=7.0, color=DARK_NAVY,
                  ha='center', va='bottom',
                  arrowprops=dict(arrowstyle='->', color=DARK_NAVY, lw=0.7))
    ax_d.set_xlim(5.5, 600)
    ax_d.set_ylim(3e-4, 0.6)
    ax_d.set_xlabel('degree $n$', labelpad=1)
    ax_d.set_ylabel('window end $a_{\\max}(n)$', labelpad=1)
    ax_d.set_title('(d) Windows at $c = 1/2$', pad=4)
    ax_d.legend(loc='lower left', frameon=True, facecolor='white',
                edgecolor=RULE, borderpad=0.3, handlelength=1.4,
                labelspacing=0.25, borderaxespad=0.2, framealpha=1.0)
    ax_d.grid(True, which='major', zorder=0)

    for ax in (ax_a, ax_b, ax_c, ax_d):
        tidy(ax)
    return save(fig, outpath, dpi, BODY_MIN_PT)


# ---------------------------------------------------------------------------
# Driver
# ---------------------------------------------------------------------------


def build_parser():
    parser = argparse.ArgumentParser(
        description='Draw the four images for the Sendov '
        'critical-gap paper.')
    parser.add_argument('-o', '--outdir', default=str(HERE),
                        help='directory for the PNGs and figures.out '
                        '(default: this script\'s directory)')
    parser.add_argument('-i', '--datadir', default=str(DATA),
                        help='directory of JSON inputs and axioms.out '
                        '(default: ../data)')
    parser.add_argument('-d', '--dpi', type=int, default=300,
                        help='output resolution (default: 300)')
    return parser


def receipt_line(name, path, meta, dpi):
    w_in, h_in = meta['inches']
    px = (round(w_in * dpi), round(h_in * dpi))
    line = (f'{name}: pixels={px[0]}x{px[1]} inches={w_in:.2f}x{h_in:.2f} '
            f'dpi={dpi} min_font_pt={meta["min_pt"]}')
    if name == 'hero_graphic.png':
        line += f' aspect={w_in / h_in:.2f}:1'
    return line + f' sha256={hashlib.sha256(path.read_bytes()).hexdigest()}'


def main(argv=None):
    args = build_parser().parse_args(argv)
    t0 = time.perf_counter()
    configure_style()
    src = load_sources(pathlib.Path(args.datadir).resolve())
    outdir = pathlib.Path(args.outdir).resolve()
    outdir.mkdir(parents=True, exist_ok=True)
    makers = (make_hero_graphic, make_discovery_architecture,
              make_quartic_certificate, make_schur_cohn_witnesses)
    meta = {}
    for name, maker in zip(NAMES, makers):
        meta[name] = maker(outdir / name, src, args.dpi)
    w_in, h_in = HERO_SIZE_IN
    if not 3.2 <= w_in / h_in <= 4.2:
        meta['hero_graphic.png']['faults'].append('hero aspect out of range')
    import matplotlib
    import platform
    import PIL
    lines = [
        'Sendov critical-gap figures (make_figures.py)',
        f'plotting stack: Python {platform.python_version()}, '
        f'Matplotlib {matplotlib.__version__}, NumPy {np.__version__}, '
        f'Pillow {PIL.__version__}',
    ]
    lines += [receipt_line(n, outdir / n, meta[n], args.dpi) for n in NAMES]
    lines += [f'{n}: {note}' for n in NAMES for note in meta[n].get('notes',
                                                                      ())]
    faults = [f'{n}: {f}' for n in NAMES for f in meta[n]['faults']]
    lean = src['lean']
    tiers = ', '.join(f'{k} {t}' for t, k in SUPPORT_TIERS)
    lines.append(f'claim ledger: main {lean["main_cmp"]}/{lean["main"]} '
                 'compared (main list checked against comparator.json); supporting '
                 f'{lean["support"]} = {tiers} (constant in this script: '
                 'data/ holds no per-claim tiers; matches trust-boundary.json,'
                 ' which lies outside data/ and is not read)')
    lines.append(f'layout faults: {len(faults)}')
    text = '\n'.join(lines + faults) + '\n'
    (outdir / 'figures.out').write_text(text, encoding='utf-8')
    print(text, end='')
    print(f'elapsed {time.perf_counter() - t0:.1f} s', file=sys.stderr)
    return 1 if faults else 0


if __name__ == '__main__':
    raise SystemExit(main())
