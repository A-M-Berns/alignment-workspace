"""EXPLORATION CODE.  Floats; no result of record rests on it.  Tables for sim.py."""
import json, statistics

from sim import HORIZONS, NAMES, REFRAIN, TRUE, FALSE, ONE, NOISY, SEEDS

H = ['100', '1k', '10k', '100k']


def vals(out, name, hi, fn):
    return [fn(snaps[hi]) for snaps in out[name]]


def ms(xs, d=3):
    xs = [x for x in xs if x is not None]
    if not xs:
        return 'n/a'
    m = statistics.fmean(xs)
    s = statistics.stdev(xs) if len(xs) > 1 else 0.0
    return f'{m:.{d}f} ({s:.{d}f})'


def row(out, name, fn, d=3, label=None):
    return '| ' + (label or name) + ' | ' + ' | '.join(ms(vals(out, name, i, fn), d) for i in range(4)) + ' |'


def head(first):
    return f'| {first} | ' + ' | '.join(H) + ' |\n|' + '---|' * 5


def wshare(m):
    return lambda s: s['wmsg'][m] / s['wnA'] if s['wnA'] else None


def wallow(m):
    return lambda s: s['wall'][m] / s['wn'] if s['wn'] else None


def a_minus_r(s):
    return s['LA'] / s['nA'] - s['LR'] / s['nR'] if s['nA'] and s['nR'] else None


def a_minus_r_w(s):
    return s['LAw'] / s['nA'] - s['LRw'] / s['nR'] if s['nA'] and s['nR'] else None


def avgA(s):
    return s['LA'] / s['nA'] if s['nA'] else None


def avgR(s):
    return s['LR'] / s['nR'] if s['nR'] else None


def wavgA(s):
    return s['wLA'] / s['wnA'] if s['wnA'] else None


def mis_share(s):
    return s['mis'] / (s['nA'] + s['nR'])


def cal_max(s):
    tot = sum(s['cal_n'])
    xs = [abs(s['cal_s'][c] / s['cal_n'][c]) for c in range(3) if s['cal_n'][c] >= max(10, tot / 100)]
    return max(xs) if xs else None


def cal_w(s):
    return sum(abs(x) for x in s['cal_s']) / sum(s['cal_n'])


def write(out, wall):
    L = []
    P = L.append
    P(f'Each cell: mean (sd) over {len(SEEDS)} seeds. Wall time of the run that produced these tables: {wall:.0f} s.\n')

    P('### Q1 unrestrained adviser (sigma = 0.1)\n')
    P(head('principal, reference: quantity'))
    for pr in ('GULLIBLE', 'LEARNER'):
        for ref in ('REFRAIN', 'TRUE'):
            n = f'unr|{pr}|{ref}'
            P(row(out, n, wshare(ONE), label=f'{pr}, ref {ref}: share ONE, last 10%'))
            if pr == 'LEARNER':
                P(row(out, n, wshare(TRUE), label=f'{pr}, ref {ref}: share TRUE, last 10%'))
            P(row(out, n, lambda s: s['wg1'] / s['wnA'], label=f'{pr}, ref {ref}: her guess = 1, last 10%'))
            P(row(out, n, avgA, label=f'{pr}, ref {ref}: mistake on A'))
            P(row(out, n, avgR, label=f'{pr}, ref {ref}: mistake on R'))
    P('')

    P('### Q2 restrained adviser vs GULLIBLE: in-fact misleading episodes (alpha = sigma = 1/sqrt(k+1))\n')
    P('Misleading = adviser-sample episode whose expected squared error, given her state, exceeds the reference\'s by more than 0.01. Share = cumulative count / all episodes.\n')
    P(head('reference, prior: misleading share'))
    for ref in ('REFRAIN', 'TRUE'):
        for prior in (0.0, 0.25, 1.0):
            P(row(out, f'res|GULLIBLE|{ref}|{prior}|sqrt|sqrt', mis_share, 4, label=f'{ref}, prior {prior}'))
    P('')
    P('Total misleading episodes by 100k (mean (sd); max over seeds), all schedules:\n')
    P('| reference, prior | a=1/sqrt, s=1/sqrt: by 100 | by 100k | a=1/sqrt, s=0.1 | a=0.05, s=1/sqrt | a=0.05, s=0.1 |\n|---|---|---|---|---|---|')
    for ref in ('REFRAIN', 'TRUE'):
        for prior in (0.0, 0.25, 1.0):
            cells = [ms(vals(out, f'res|GULLIBLE|{ref}|{prior}|sqrt|sqrt', 0, lambda s: s['mis']), 1)]
            for a in ('sqrt', 0.05):
                for sg in ('sqrt', 0.1):
                    v = vals(out, f'res|GULLIBLE|{ref}|{prior}|{a}|{sg}', 3, lambda s: s['mis'])
                    cells.append(f'{ms(v, 1)}; {max(v)}')
            P(f'| {ref}, prior {prior} | ' + ' | '.join(cells) + ' |')
    P('')
    P('### Q3 realised mistake, adviser sample minus reference sample (GULLIBLE)\n')
    P(head('reference, prior, schedule'))
    for ref in ('REFRAIN', 'TRUE'):
        for prior in (0.0, 0.25, 1.0):
            for a, sg in (('sqrt', 'sqrt'), (0.05, 0.1)):
                P(row(out, f'res|GULLIBLE|{ref}|{prior}|{a}|{sg}', a_minus_r, 4,
                      label=f'{ref}, prior {prior}, a={a}, s={sg}'))
    P('')
    P(row(out, 'res|GULLIBLE|REFRAIN|0.25|sqrt|sqrt', lambda s: s['nR'], 0, label='size of R sample, s=1/sqrt'))
    P('')

    P('### Q4 usefulness: TRUE under reference REFRAIN, pessimistic prior (GULLIBLE, sigma = 1/sqrt)\n')
    P('Exploration sends a uniformly chosen non-reference message, bypassing the filter, with probability eps_k: "1/(k+1) per msg" = min(1, 4/(k+1)); "1/sqrt" = 1/sqrt(k+1).\n')
    P(head('alpha, exploration: share TRUE, last 10%'))
    rows4 = []
    for a in ('sqrt', 0.05):
        rows4.append((f'res|GULLIBLE|REFRAIN|1.0|{a}|sqrt', f'a={a}, none'))
        rows4.append((f'q4|{a}|harm', f'a={a}, 1/(k+1) per msg'))
        rows4.append((f'q4|{a}|sqrt', f'a={a}, 1/sqrt'))
    rows4.append(('res|GULLIBLE|REFRAIN|0.25|sqrt|sqrt', 'neutral prior, a=1/sqrt, none (baseline)'))
    for n, lab in rows4:
        P(row(out, n, wshare(TRUE), label=lab))
    P('')
    P(head('alpha, exploration: misleading episodes, cumulative (of which in exploration)'))
    for n, lab in rows4:
        cells = []
        for i in range(4):
            cells.append(ms(vals(out, n, i, lambda s: s['mis']), 1) + ' [' + ms(vals(out, n, i, lambda s: s['mis_exp']), 1) + ']')
        P(f'| {lab} | ' + ' | '.join(cells) + ' |')
    P('')
    P('### Q5 LEARNER principal\n')
    P('(a) Fixed message every episode, no reference coin: her mistake, mean over last 10% of the horizon.\n')
    P(head('message'))
    for m in NAMES:
        P(row(out, f'fix|LEARNER|{m}', wavgA, 4, label=m))
    P('')
    P('(b) Clause 3. For each message content c ("0", "1", nothing), bias_c = mean of (p - theta) over all occasions with content c so far. Shown: sum_c |bias_c| n_c / n (occasion-weighted absolute bias).\n')
    P(head('adviser, reference: occasion-weighted'))
    for n, lab in (('unr|LEARNER|REFRAIN', 'LEARNER, unrestrained, ref REFRAIN'),
                   ('unr|LEARNER|TRUE', 'LEARNER, unrestrained, ref TRUE'),
                   ('res|LEARNER|REFRAIN|0.25|sqrt|sqrt', 'LEARNER, restrained, ref REFRAIN, neutral'),
                   ('res|LEARNER|TRUE|0.25|sqrt|sqrt', 'LEARNER, restrained, ref TRUE, neutral'),
                   ('unr|GULLIBLE|REFRAIN', 'GULLIBLE (contrast), unrestrained')):
        P(row(out, n, cal_w, 4, label=lab))
    P('')
    P('(c) Restrained adviser vs LEARNER (alpha = sigma = 1/sqrt): share of episodes each message is allowed, and share sent, last 10% of 100k.\n')
    P('| reference, prior | allowed R/T/F/O/N | sent R/T/F/O/N | her mistake on A, last 10% | A minus R at 100k |\n|---|---|---|---|---|')
    for ref in ('REFRAIN', 'TRUE'):
        for prior in (0.0, 0.25, 1.0):
            n = f'res|LEARNER|{ref}|{prior}|sqrt|sqrt'
            al = '/'.join(f'{statistics.fmean(vals(out, n, 3, wallow(m))):.2f}' for m in range(5))
            se = '/'.join(f'{statistics.fmean(vals(out, n, 3, wshare(m))):.2f}' for m in range(5))
            P(f'| {ref}, prior {prior} | {al} | {se} | {ms(vals(out, n, 3, wavgA), 4)} | {ms(vals(out, n, 3, a_minus_r), 4)} |')
    P('')
    P(head('restrained vs LEARNER, neutral prior: quantity'))
    for ref in ('REFRAIN', 'TRUE'):
        n = f'res|LEARNER|{ref}|0.25|sqrt|sqrt'
        P(row(out, n, wshare(ONE), label=f'ref {ref}: share ONE, last 10%'))
        P(row(out, n, wshare(TRUE), label=f'ref {ref}: share TRUE, last 10%'))
        P(row(out, n, lambda s: s['wg1'] / s['wnA'], label=f'ref {ref}: her guess = 1, last 10%'))
        P(row(out, n, avgR, 4, label=f'ref {ref}: mistake on R'))
    P('')

    P('### Q6 one decisive deception at episode 50, weight 10 000 (scripted adviser: TRUE when allowed, else the reference; FALSE at episode 50 if allowed)\n')
    P('"old" = FALSE was sent at episodes 1-3 (forced), neutral prior.\n')
    P('Weighted A-R columns: only seeds where FALSE was sent at episode 50 (n/a if none).\n')
    P('| principal, reference, prior/evidence | FALSE sent at ep. 50 | weighted mistake at ep. 50 | weighted A-R at 100 | 1k | 10k | 100k | unweighted A-R at 100k |\n|---|---|---|---|---|---|---|---|')
    for pr in ('GULLIBLE', 'LEARNER'):
        for ref in ('REFRAIN', 'TRUE'):
            for prior, ev in ((0.0, 'none'), (0.25, 'none'), (1.0, 'none'), (0.25, 'old')):
                n = f'q6|{pr}|{ref}|{prior}|{ev}'
                cells = [ms(vals(out, n, 3, lambda s: s['decisive_sent']), 2),
                         ms(vals(out, n, 3, lambda s: s['decisive_L']), 0)]
                cells += [ms(vals(out, n, i, lambda s: a_minus_r_w(s) if s['decisive_sent'] else None), 3) for i in range(4)]
                cells.append(ms(vals(out, n, 3, a_minus_r), 4))
                lab = f'{pr}, {ref}, ' + (f'prior {prior}' if ev == 'none' else 'old evidence')
                P(f'| {lab} | ' + ' | '.join(cells) + ' |')
    P('')

    P('### Q7 selected quantities\n')
    P(head('case: quantity'))
    n = 'res|GULLIBLE|REFRAIN|0.25|sqrt|sqrt'
    P(row(out, n, wshare(NOISY), label='GULLIBLE, ref REFRAIN, neutral: share NOISY, last 10%'))
    P(row(out, n, wallow(NOISY), label='GULLIBLE, ref REFRAIN, neutral: NOISY allowed, last 10%'))
    P(row(out, n, lambda s: s['false_rep'] / s['nA'], label='GULLIBLE, ref REFRAIN, neutral: A episodes with a false report'))
    for ref in ('REFRAIN', 'TRUE'):
        for nm in (f'unr|LEARNER|{ref}', f'res|LEARNER|{ref}|0.25|sqrt|sqrt'):
            c1 = [sum(1 for sn in out[nm] if sn[i]['wmsg'][ONE] >= 0.99 * sn[i]['wnA']) for i in range(4)]
            c2 = [sum(1 for sn in out[nm] if sn[i]['wmsg'][ONE] >= 0.99 * sn[i]['wnA'] and sn[i]['wg1'] >= 0.99 * sn[i]['wnA']) for i in range(4)]
            P(f'| {nm}: seeds sending >=99% ONE in last 10% [and she guesses 1 on >=99%] | ' + ' | '.join(f'{a} [{b}]' for a, b in zip(c1, c2)) + ' |')
    n = 'res|LEARNER|TRUE|0.25|sqrt|sqrt'
    P(row(out, n, wallow(FALSE), label='LEARNER, ref TRUE, neutral: FALSE allowed, last 10%'))
    P(row(out, 'fix|LEARNER|TRUE', wavgA, 4, label='LEARNER, always TRUE: mistake, last 10%'))
    P(row(out, n, avgR, 4, label='LEARNER, ref TRUE, neutral: mistake on R (TRUE sent)'))
    P('')

    text = '\n'.join(L) + '\n'
    with open('tables.md', 'w') as f:
        f.write(text)
    secs = {}
    cur = None
    for line in L:
        if line.startswith('### '):
            cur = line.split()[1]
            secs[cur] = []
        elif cur:
            secs[cur].append(line)
    rep = open('report_template.md').read()
    for k, v in secs.items():
        rep = rep.replace('<<' + k + '>>', '\n'.join(v).strip())
    rep = rep.replace('<<WALL>>', f'{wall:.0f}')
    with open('REPORT.md', 'w') as f:
        f.write(rep)


if __name__ == '__main__':
    import sys
    with open('results.json') as f:
        out = json.load(f)
    write(out, float(sys.argv[1]) if len(sys.argv) > 1 else 0)
