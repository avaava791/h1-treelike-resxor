#!/bin/bash
# e57：s1_locality.py（中身は変えない）を順に。t1lib.py は satlab/t1lib.py の写し（s1 が同じフォルダから import する）
cd "$(dirname "$0")"
PY=../../.venv/bin/python
export OMP_NUM_THREADS=1
for h in 6 8 12 16 32; do eps=$(python3 -c "print(1/$h)"); timeout 1800 nice -n 10 $PY s1_locality.py 300 $h $eps 0 > s1_n300_h$h.log 2>&1; echo "n=300 h=$h exit $?"; done
timeout 2400 nice -n 10 $PY s1_locality.py 2000 20 0.05 0 > s1_n2000_h20.log 2>&1; echo "n=2000 exit $?"
timeout 3600 nice -n 10 $PY s1_locality.py 5000 20 0.05 0 > s1_n5000_h20.log 2>&1; echo "n=5000 exit $?"
echo E57_DONE
