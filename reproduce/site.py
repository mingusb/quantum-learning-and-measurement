"""Regenerate the portable Pages site from the two verified archives.

Run python reproduce/site.py. No network connection or third-party package is needed.
"""
import base64
import gzip
import hashlib
import json
import re
import zipfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
SITE = HERE.parent / "docs"

def compact(obj):
    return json.dumps(obj, ensure_ascii=False, separators=(",", ":")).replace("<", "\\u003c")

def put(path, text):
    path = SITE / path
    raw = text.encode("utf8")
    if path.exists() and path.read_bytes() == raw:
        return
    tmp = path.with_suffix(".temp")
    tmp.write_bytes(raw)
    tmp.replace(path)

def types_of(v):
    text = v["elaborated_types"].replace("\r\n", "\n")
    spans = list(re.finditer(r"(?m)^(\S+)", text))
    table = {}
    for i, m in enumerate(spans):
        name = m[1].split(".{", 1)[0]
        end = spans[i + 1].start() if i + 1 < len(spans) else len(text)
        entry = text[m.start():end].strip()
        assert table.setdefault(name, entry) == entry
    return table

def collect(z, index):
    v = json.loads(z.read("verification.json"))
    summary = index["summary"]
    modules = v["modules"]
    types = types_of(v)
    assert v["library"] == summary["library"]
    assert len(modules) == v["total_modules"] == summary["modules"]
    assert len(types) == summary["unique"]
    articles = {}
    for section in index["sections"]:
        for m, names in section["refs"].items():
            assert index["sources"][m] == v["source_hashes"][m + ".lean"]
            for name in names:
                t = index["types"][name]
                assert t["type"] == types[name] and t["axioms"] == modules[m]["axioms"][name]
            articles.setdefault(m, []).append([section["id"], section["title"], names])
    catalog = {}
    count = 0
    seen = set()
    lines = 0
    for m in sorted(modules):
        x = modules[m]
        assert x["kernel_replay"] and x["axioms_requested"] == len(x["axioms"]) > 0
        assert set(x["depends"]).issubset(modules)
        source = z.read(m + ".lean")
        digest = hashlib.sha256(source).hexdigest()
        assert digest == v["source_hashes"][m + ".lean"]
        rows = source.decode("utf8").splitlines()
        assert len(rows) == x["lines"], (m, len(rows), x["lines"])
        lines += len(rows)
        ns = []
        visible = {}
        for n, ax in x["axioms"].items():
            assert set(ax) <= {"propext", "Classical.choice", "Quot.sound"}
            seen.add(n)
            count += 1
            ns.append(n)
            visible[n] = [types[n], ax]
        block = {"types":visible, "src":source.decode("utf8"), "hash":digest,
                 "refs":articles.get(m, []), "deps": x["depends"]}
        packed = gzip.compress(compact(block).encode("utf8"), compresslevel=6, mtime=0)
        assert json.loads(gzip.decompress(packed)) == block
        catalog[m] = [ns, len(rows), base64.b64encode(packed).decode("ascii"), x["depends"]]
    assert seen == set(types) and lines == summary["lines"]
    assert count == summary["reports"] == v["total_axiom_reports"]
    return compact({"catalog":catalog, "summary":summary})

def main():
    with zipfile.ZipFile(SITE / "Derivations.zip") as z:
        index = json.loads(z.read("Index.json"))
        page = z.read("Derivations.html").decode("utf8")
        assert page.encode("utf8") == (SITE / "Derivations.html").read_bytes()
        assert z.read("LEAN.txt").decode() == index["summary"]["archive"]
    with zipfile.ZipFile(SITE / "lean.zip") as z:
        corpus = collect(z, index)
    library = (HERE / "library.in.html").read_text(encoding="utf8")
    assert library.count("__CORPUS__") == 1
    put("library.html", library.replace("__CORPUS__", corpus))
    # Keep the single-file guide reproducible. The Pages index adds the PDF
    # links and a route from each displayed statement to its source module.
    additions = (HERE / "navigation.in.html").read_text(encoding="utf8")
    assert page.count("</body>") == 1
    put("index.html", page.replace("</body>", additions + "\n</body>"))
    print("Linked", index["summary"]["archive"], "to", index["summary"]["sections"], "passages")

if __name__ == "__main__":
    main()
