#!/bin/bash
cd "$(dirname "$0")"; export OMP_NUM_THREADS=1; PY=../../.venv/bin/python
timeout 1500 nice -n 10 $PY e56.py 200 10 10; echo "n=200 exit $?"
timeout 1800 nice -n 10 $PY e56.py 400 10 10; echo "n=400 exit $?"
timeout 2400 nice -n 10 $PY e56.py 1000 5 8; echo "n=1000 exit $?"
echo E56_DONE
