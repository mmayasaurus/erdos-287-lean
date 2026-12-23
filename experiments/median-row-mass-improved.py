"""Repeat the exact modular-repair and mass experiment at central
ratios m/M=.25 and .30, where full harmonic mass exceeds 1 and the
odd backbone begins below 1."""
exec(open('median-row-mass.py').read().replace("(.2,.37)","(.25,.30)").replace("(10000,100000,1000000,4000000)","(100000,1000000,4000000)"))
