#!/usr/bin/env python3
"""Build the playground with only its public renderer exported to JavaScript."""
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent


def renderer_only(module):
    code, separator, exports = module.rpartition("export default {")
    render = re.findall(r'^  "render": (.+),$', exports, re.MULTILINE)
    if not separator or len(render) != 1 or exports.strip().splitlines()[-1] != "};":
        raise ValueError("Unexpected Bend module exports; expected one render entry")
    return code + "export default {render: " + render[0] + "};\n"


def main():
    output = Path(sys.argv[1]).resolve()
    (HERE.parent / "out").mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=HERE.parent / "out") as directory:
        work = Path(directory)
        module = work / "render.mjs"
        subprocess.run(["bend", str(HERE / "render.bend"), "-o", str(module)], check=True)
        module.write_text(renderer_only(module.read_text()))
        html = (HERE / "index.html").read_text().replace("./render.bend", "./render.mjs")
        html = html.replace("../style.css", "../../style.css")
        page = work / "index.html"
        page.write_text(html)
        subprocess.run(["bend", str(page), "-o", str(output)], check=True)


if __name__ == "__main__":
    main()
