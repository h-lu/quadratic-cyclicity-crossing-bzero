"""Verify the distributed Lean 4.36 port against the pinned upstream hashes."""
from pathlib import Path
import hashlib
import tempfile
import subprocess
import re

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def require(test, msg):
    if not test:
        raise SystemExit(msg)

root = Path(__file__).resolve().parent.parent
evidence = root / 'vendor/evidence'
refs = {path: sha for sha, path in (line.split('  ',1) for line in
    (evidence / 'upstream.sha256').read_text().splitlines())}
files = {str(p.relative_to(root)) for p in (root / 'vendor').rglob('*.lean')}
require(len(refs) == 946 and set(refs) == files, 'Unexpected vendor source set')
require(digest(root/'vendor/LICENSE') == '5bc74cbb31600d059b159b93eeac5ebe05c8eee36073c55fb291a825693255df', 'Licence mismatch')
bad = re.compile(r'\b(?:sorry|admit|sorryAx|native_decide|axiom|opaque|unsafe|implemented_by|run_cmd|run_tac)\b')
with tempfile.TemporaryDirectory(dir=root) as tmp:
    changed = set()
    for p in files:
        require(not bad.search((root/p).read_text()), 'Unexpected mechanism in ' + p)
        if digest(root/p) != refs[p]:
            changed.add(p)
            out = Path(tmp)/p
            out.parent.mkdir(parents=True,exist_ok=True)
            out.write_bytes((root/p).read_bytes())
    require(len(changed) == 8, 'Unexpected number of adaptations')
    subprocess.run(['patch','--silent','--fuzz=0','--batch','-R','-p1','-i',str(evidence/'lean436.patch')],cwd=tmp,check=True)
    for p in changed:
        require(digest(Path(tmp)/p) == refs[p], 'Upstream mismatch in ' + p)
print('Verified all 946 FourCycles sources, including 8 patched for Lean 4.36.')
