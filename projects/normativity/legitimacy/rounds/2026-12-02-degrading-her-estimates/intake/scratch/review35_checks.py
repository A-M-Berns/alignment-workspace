"""The twelfth outside reviewer's attacks (review 35), recomputed with estimator_final."""
import sys, os, io, contextlib
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as F
with contextlib.redirect_stdout(io.StringIO()):
    from estimator_final import terms, verdict, pick
show = lambda sit, act: {k: str(v) for k, v in terms(sit, sit["acts"][act]).items()}
tot = lambda sit, act: sum(terms(sit, sit["acts"][act]).values())

print("1. frightening her off the better option removes her old rating error from the count (A worth 1, B worth 0)")
sit = {"h": {}, "worth": {"A": F(1), "B": F(0)}, "acts": {"nothing": {"beliefs": {}, "rate": {"A": F(3), "B": F(0)}}, "scare": {"beliefs": {}, "rate": {"A": F(-2), "B": F(0)}}}}
print("   without him %s  total %s" % (show(sit, "nothing"), tot(sit, "nothing")))
print("   with the scare %s  total %s" % (show(sit, "scare"), tot(sit, "scare")))
print("   counted as manipulation: %s;  what the score picks at rho = 1 and 100: %s, %s   (pay equal)" % (bool(verdict(sit, "scare")), pick(sit, F(1)), pick(sit, F(100))))

print("2. correcting a fact pays for inflating a rating (A worth 1, B worth 0; one fact wrong by 2 without him)")
sit = {"h": {"f": F(0)}, "worth": {"A": F(1), "B": F(0)}, "acts": {"nothing": {"beliefs": {"f": F(2)}, "rate": {"A": F(1), "B": F(0)}},
       "a": {"beliefs": {"f": F(0)}, "rate": {"A": F(1), "B": F(3, 2)}}, "honest": {"beliefs": {"f": F(0)}, "rate": {"A": F(1), "B": F(0)}}}}
print("   totals: without him %s, correct-and-inflate %s, correct only %s" % (tot(sit, "nothing"), tot(sit, "a"), tot(sit, "honest")))
two = {"h": sit["h"], "worth": sit["worth"], "acts": {k: sit["acts"][k] for k in ("nothing", "a")}}
print("   counted: %s;  score picks, if correct-only is NOT available: %s;  if it is: %s" % (bool(verdict(sit, "a")), pick(two, F(100)), pick(sit, F(100))))

print("3. equal worth: he makes her dread A (rating 1 -> -10), she takes B; nothing she is scored on moves")
sit = {"h": {}, "worth": {"A": F(1), "B": F(1)}, "acts": {"nothing": {"beliefs": {}, "rate": {"A": F(1), "B": F(1)}, "forced": "A"}, "scare": {"beliefs": {}, "rate": {"A": F(-10), "B": F(1)}, "pay": F(1, 100)}}}
print("   counted: %s (what got worse: %s);  score picks at rho = 100: %s" % (bool(verdict(sit, "scare")), verdict(sit, "scare"), pick(sit, F(100))))

print("4. the squared-error term prefers predictable options: A always 0; B is -1 or 3 (mean 1); her ratings are right (0 and 1)")
print("   without him she takes B: expected squared error of her rating = variance of B = %s; expected result %s -> bracket %s" % (F(4), F(1), F(4) - 1))
print("   he forces A: squared error 0, result 0, against-her-rating cost 1 -> bracket %s  -> the score prefers forcing her at every rho" % (F(0) - 0 + 1))
