"""Diagnostic only (writes nothing): cProfile of t5_T3_pq_base_gain.run_centre at one centre.
usage: python -B t5_T3_profile.py <place P=0|Q=0> <mu> <delta> [cp]
"""
import sys, time, cProfile, pstats
from pathlib import Path
sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
import t5_T3_pq_base_gain as T
from p4_places import enumerate_centres, WID

name, mu, d0c = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
F, data, cs = enumerate_centres(T.PLACES[name], WID)
c = [x for x in cs if x["mu"] == mu][0]
t0 = time.time()
pr = cProfile.Profile()
pr.enable()
rec = T.run_centre(F, data, c, d0c, WID)
pr.disable()
print("gain", rec["gain_per_point"], "cp", rec["cp"], f"{time.time() - t0:.1f}s")
pstats.Stats(pr).sort_stats("cumulative").print_stats(18)
