#!/usr/bin/env bash
# Rebuild every Arrangement/ThirdRow*.lean from source in dependency order (writes oleans
# under proofs/.lake/build/lib/lean). Stops at the first failure. Usage: scripts/rebuild_third_row.sh
set -u
cd "$(dirname "$0")/../proofs" || exit 1
order=$(python3 - <<'PY'
import re,glob,os
fs={os.path.basename(f)[:-5]:f for f in glob.glob('Arrangement/ThirdRow*.lean')}
deps={n:[m for m in re.findall(r'^import Arrangement\.(\w+)',open(f).read(),re.M) if m in fs] for n,f in fs.items()}
done=[];seen=set()
def go(n):
    if n in seen: return
    seen.add(n)
    for d in deps[n]: go(d)
    done.append(n)
for n in sorted(fs): go(n)
print(' '.join(done))
PY
)
for n in $order; do
  start=$(date +%s)
  if timeout 590 lake env lean -o ".lake/build/lib/lean/Arrangement/$n.olean" "Arrangement/$n.lean" 2>&1 | grep -E "error|sorry"; then
    echo "FAIL $n"; exit 1
  fi
  echo "ok $n $(( $(date +%s) - start ))s"
done
echo ALLOK
