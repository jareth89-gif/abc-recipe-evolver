#!/usr/bin/env python3
"""Download the 20 EPFL benchmark AIGs from a pinned commit of github.com/lsils/benchmarks.
The circuits are not redistributed in this repository."""
import os, sys, urllib.request
SHA = "82d8cc6910419298e713a46644ed59fd3df53038"
ARITH = ["adder", "bar", "div", "hyp", "log2", "max", "multiplier", "sin", "sqrt", "square"]
RANDOM = ["arbiter", "cavlc", "ctrl", "dec", "i2c", "int2float", "mem_ctrl", "priority", "router", "voter"]
dest = sys.argv[1] if len(sys.argv) > 1 else "circuits"
os.makedirs(dest, exist_ok=True)
for group, names in (("arithmetic", ARITH), ("random_control", RANDOM)):
    for n in names:
        url = "https://raw.githubusercontent.com/lsils/benchmarks/%s/%s/%s.aig" % (SHA, group, n)
        urllib.request.urlretrieve(url, os.path.join(dest, n + ".aig"))
        print("fetched", n)
