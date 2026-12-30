from pathlib import Path
base = Path(__file__).resolve().parents[1]
data, art = base / 'green-results', base / 'green'
for folder in (data, art):
    folder.mkdir(parents=True, exist_ok=True)

