#!/usr/bin/env python3
"""EXPLORATION CODE.  Floats; no result of record rests on it.

A shortened deterministic configuration of sim.py for the repository runner: three single
runs, each repeated, about two seconds.  It checks that the code runs, that a fixed seed
reproduces its run exactly, and two observations STATEMENT.md cites as observations.
"""
import sys

import sim

C = sim.configs()
failed = 0


def check(name, ok):
    global failed
    failed += 0 if ok else 1
    print(("ok    " if ok else "FAIL  ") + "sim smoke: " + name)


lock = "res|GULLIBLE|REFRAIN|1.0|0.05|sqrt"
a, b = sim.run(C[lock], 0), sim.run(C[lock], 0)
check("a fixed seed reproduces its run exactly", a == b)
check("pessimistic initial forecasts, no exploration: the truthful message is never sent",
      a[-1]["msgA"][sim.TRUE] == 0)
unr = sim.run(C["unr|GULLIBLE|REFRAIN"], 0)[-1]
check("unrestrained against a principal who believes: he says '1' on over 9/10 of the last tenth",
      unr["wmsg"][sim.ONE] > 0.9 * unr["wnA"])
expl = sim.run(C["q4|0.05|harm"], 0)[-1]
check("with exploration outside the rule the truthful message is sent, and misleading episodes occur in exploration",
      expl["msgA"][sim.TRUE] > 0 and expl["mis_exp"] > 0)
sys.exit(1 if failed else 0)
