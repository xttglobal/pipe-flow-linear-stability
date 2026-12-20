"""Check provenance separately from the current arithmetic records."""
from pathlib import Path
from hashlib import sha256
import csv

base = Path(__file__).resolve().parent
archive = base / 'historical'
original = {name:digest for digest,name in
            (line.split() for line in (archive / 'notes.manifest').read_text().splitlines())}
with (archive / 'register.tsv').open() as stream:
    rows = list(csv.DictReader(stream, delimiter='\t'))
if len(rows) != 140 or len({r['original_path'] for r in rows}) != 140:
    raise ValueError('incomplete historical register')
if len(original) != 97 or original != {r['original_path']:r['sha256'] for r in rows
                                       if r['original_path'].startswith('notes/')}:
    raise ValueError('historical manifest mismatch')
for row in rows:
    name, digest, kind = row['original_path'], row['sha256'], row['kind']
    if kind == 'summary' and name == 'notes/certificate-results.log':
        continue
    if kind == 'source' and (base / name).is_file():
        continue  # Source digests here refer to the historical editions.
    if kind not in ('historical', 'input'):
        raise ValueError(name)
    path = (archive if kind == 'historical' else base) / name
    if sha256(path.read_bytes()).hexdigest() != digest:
        raise ValueError(name)
