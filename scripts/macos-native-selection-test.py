#!/usr/bin/env python3
"""Check the macOS matrix against changed native packages."""
from pathlib import Path
import os
import subprocess
import tempfile
import textwrap

root = Path(__file__).resolve().parents[1]
workflow = (root / ".github/workflows/ci.yml").read_text()
selection = workflow.split("          native=$(\n", 1)[1].split("          )\n", 1)[0]
script = "native=$(\n" + textwrap.dedent(selection) + '\n)\nprintf "%s" "$native"\n'
packages = ["commands", "webhooks", "f32array", "bits", "hash", "runner", "websocket"]
cases = [(package, [package]) for package in packages]
cases += [
    (" ".join(packages), packages),
    ("bytes", []),
    ("", []),
    ("bytes commands wire", ["commands", "wire"]),
]
for changed, expected in cases:
    result = subprocess.run(
        ["bash", "-e", "-c", script], cwd=root,
        env=dict(os.environ, pkgs=changed), capture_output=True, text=True, check=True,
    )
    assert result.stdout.splitlines() == expected, (changed, result.stdout, expected)
print(f"PASS macOS native selection: {len(cases)} changed-package cases")

changed = "\n".join([
    "regex/LAWS.bend", "regex/PROOF.bend", "regex/dfa-proof.bend", "regex/README.md", "regex/VERSION",
    "zlib/LAWS.bend", "zlib/zlib.bend",
    "http/check.bend",
    "dns/effs/dns.c",
])
for pkgs, expected in [
    (["regex", "zlib", "http", "dns", "bytes"], ["zlib", "http", "dns"]),
    (["regex"], []),
    ([], []),
]:
    result = subprocess.run(
        ["scripts/runtime-packages.sh", *pkgs], cwd=root, input=changed,
        capture_output=True, text=True, check=True,
    )
    assert result.stdout.splitlines() == expected, (pkgs, result.stdout, expected)
assert 'scripts/runtime-packages.sh "${names[@]}"' in workflow
print("PASS macOS lanes: proof-only, doc, and VERSION changes skip runtime lanes")

with tempfile.TemporaryDirectory() as tmp:
    bend = Path(tmp) / "bend"
    bend.write_text(
        '#!/bin/bash\nset -eu\n'
        'printf "%s\\n" "$*" >> "$BEND_LOG"\n'
        'test "$*" = "check.bend -o $3"\n'
        'test "$(basename "$PWD")" = "$PACKAGE"\n'
        'test "$BEND_STATUS" = 0 || exit "$BEND_STATUS"\n'
        'printf \'#!/bin/bash\\necho "$PACKAGE-native-executed"\\nexit "$CHECK_STATUS"\\n\' > "$3"\n'
        'chmod +x "$3"\n'
    )
    bend.chmod(0o755)
    for package in ("runner", "websocket"):
        for compile_status, run_status in [(0, 0), (17, 0), (0, 23)]:
            log = Path(tmp) / f"bend-{package}-{compile_status}-{run_status}.log"
            result = subprocess.run(
                ["bash", "scripts/native-check.sh", package], cwd=root,
                env=dict(os.environ, PATH=tmp + os.pathsep + os.environ["PATH"],
                         PACKAGE=package, BEND_LOG=str(log), BEND_STATUS=str(compile_status),
                         CHECK_STATUS=str(run_status)),
                capture_output=True, text=True,
            )
            assert result.returncode == (compile_status or run_status), result
            assert len(log.read_text().splitlines()) == 1, result
            assert (f"{package}-native-executed" in result.stdout) == (compile_status == 0), result
assert "scripts/check.sh ${{ matrix.package }}" in workflow
assert "matrix.package == 'runner'" in workflow
job = workflow.split("\n  check:\n", 1)[1].split("\n\n", 1)[0]
assert "scripts/native-check.sh ${{ matrix.package }}" in job
print("PASS Runner and WebSocket: native compile and execution, failure propagation, and retained Bun gate")

for required in (
    "matrix.package == 'websocket'",
    "python3 -B websocket/occupied-run.py scripts/native-check.sh websocket",
    'bend websocket/check.bend -o "$RUNNER_TEMP/websocket-check.js"',
    'python3 -B websocket/occupied-run.py bun "$RUNNER_TEMP/websocket-check.js"',
):
    assert required in job, required
print("PASS WebSocket occupied-port acceptance: Linux, native and JS")

macos = workflow.split("\n  native-macos:\n", 1)[1].split("\n\n", 1)[0]
for required in [
    "if: needs.changes.outputs.native != '[]'",
    "runs-on: macos-15",
    """test "$(uname -sm)" = 'Darwin arm64'""",
    'test "$actual" = "$EXPECTED_HEAD_SHA"',
    "bun-version: ${{ env.BUN_VERSION }}",
    "scripts/install-bend.sh",
    "PACKAGES: ${{ needs.changes.outputs.native }}",
    """run: jq -r '.[]' <<<"$PACKAGES" | xargs scripts/native-macos.sh""",
]:
    assert required in macos, required
assert "matrix" not in macos and "continue-on-error" not in macos

# Stub every tool, so this tests the order of the commands and what a failure does.
native = [
    "native websocket", "bend websocket/check.bend", "bun websocket-check.js",
    "native dns", "bend dns/check.bend", "bun dns-check.js",
    "native process", "bend process/check.bend", "bun process-check.js", "ownership",
    "brew install secp256k1", "native secp256k1",
    "native time",
]
selected = ["websocket", "dns", "process", "secp256k1", "time"]
with tempfile.TemporaryDirectory() as tmp:
    top = Path(tmp)
    stub = '#!/bin/bash\nline="{}"\necho "$line" >> "$LOG"\n[ "$line" != "$FAIL" ]\n'
    for path, line in {
        "bin/bend": "bend $1", "bin/bun": "bun ${1##*/}", "bin/brew": "brew $*",
        "scripts/native-check.sh": "native $1", "process/ownership-check.sh": "ownership",
    }.items():
        (top / path).parent.mkdir(exist_ok=True)
        (top / path).write_text(stub.format(line))
        (top / path).chmod(0o755)
    (top / "websocket").mkdir()
    (top / "websocket/occupied-run.py").write_text("import subprocess, sys\nsys.exit(subprocess.call(sys.argv[1:]))\n")
    script = top / "scripts/native-macos.sh"
    script.write_text((root / "scripts/native-macos.sh").read_text())
    script.chmod(0o755)

    def lane(fail):
        log = top / "log"
        log.write_text("")
        result = subprocess.run(
            ["bash", str(script), *selected], capture_output=True, text=True,
            env=dict(os.environ, PATH=f"{top / 'bin'}{os.pathsep}{os.environ['PATH']}",
                     RUNNER_TEMP=tmp, LOG=str(log), FAIL=fail),
        )
        return result, log.read_text().splitlines()

    result, ran = lane("")
    assert result.returncode == 0 and ran == native, (result, ran)
    owner = {"ownership": "process"}
    for line in native:
        result, ran = lane(line)
        package = owner.get(line) or next(p for p in selected if p in line)
        assert result.returncode == 1, (line, result)
        assert result.stderr.splitlines()[-1] == f"failed: {package}", (line, result)
        assert "native time" in ran, (line, ran)
print(f"PASS macOS native lane: one runner, all commands in order, {len(native)} failures reported without stopping later packages")

hairpin = next(line.strip() for line in workflow.splitlines() if 'echo "hairpin=' in line)
with tempfile.TemporaryDirectory() as tmp:
    output = Path(tmp) / "output"
    for changed, expected in [("hairpin", True), ("bytes\nhairpin\nhttp", True), ("http", False), ("", False)]:
        output.write_text("")
        subprocess.run(
            ["bash", "-e", "-c", hairpin + ' >> "$GITHUB_OUTPUT"'], cwd=root,
            env=dict(os.environ, pkgs=changed, GITHUB_OUTPUT=str(output)), check=True,
        )
        assert output.read_text() == f"hairpin={str(expected).lower()}\n"
job = workflow.split("\n  hairpin-ca-macos:\n", 1)[1].split("\n  smoke:\n", 1)[0]
for required in [
    "if: needs.changes.outputs.hairpin == 'true'",
    "runs-on: macos-15",
    """test "$(uname -sm)" = 'Darwin arm64'""",
    "scripts/install-bend.sh",
    "sh hairpin/ca-check.sh\n",
    "sh hairpin/ca-check.sh js\n",
]:
    assert required in job, required
gate = workflow.split("\n  gate:\n", 1)[1]
assert "hairpin-ca-macos," in gate
assert "needs.hairpin-ca-macos.result" in gate
print("PASS macOS Hairpin CA: selection, both lanes, and required gate")

for required in [
    "ref: ${{ github.event.pull_request.head.sha || github.sha }}",
    "persist-credentials: false",
    'test "$actual" = "$EXPECTED_HEAD_SHA"',
    "bun-version: ${{ env.BUN_VERSION }}",
    "WIRE_LOOPBACK_ONLY: '1'",
    'python3 -B scripts/rss-check.py bend hairpin/check.bend -o "$RUNNER_TEMP/hairpin-check"',
    'python3 -B hairpin/occupied-run.py python3 -B wire/loopback-run.py "$RUNNER_TEMP/hairpin-check"\n',
    'bend hairpin/check.bend -o "$RUNNER_TEMP/hairpin-check.js"',
    'python3 -B hairpin/occupied-run.py python3 -B wire/loopback-run.py bun "$RUNNER_TEMP/hairpin-check.js"',
]:
    assert required in job, required
assert job.index('bend hairpin/check.bend -o "$RUNNER_TEMP/hairpin-check"') < job.index('bend hairpin/check.bend -o "$RUNNER_TEMP/hairpin-check.js"')
hairpin_gate = gate.split('case "${{ needs.hairpin-ca-macos.result }}" in', 1)[1].split("esac", 1)[0]
for result, expected in [("success", 0), ("skipped", 0), ("failure", 1), ("cancelled", 1)]:
    script = 'case "$result" in' + hairpin_gate.replace("${{ needs.hairpin-ca-macos.result }}", "$result") + "esac"
    status = subprocess.run(["bash", "-c", script], env=dict(os.environ, result=result), capture_output=True)
    assert status.returncode == expected, (result, status.returncode)
print("PASS macOS Hairpin package: both lanes, runner/head, memory ceiling, and required gate")

linux = workflow.split("\n  check:\n", 1)[1].split("\n  stream-", 1)[0]
for required in [
    "if: matrix.package == 'hairpin'",
    "WIRE_LOOPBACK_ONLY: '1'",
    'case "${{ matrix.package }}" in wire|http|hairpin) export WIRE_LOOPBACK_ONLY=1 ;; esac',
    'python3 -B scripts/rss-check.py bend hairpin/check.bend -o "$RUNNER_TEMP/hairpin-check"',
    'python3 -B hairpin/occupied-run.py python3 -B wire/loopback-run.py "$RUNNER_TEMP/hairpin-check"',
    'python3 -B hairpin/occupied-run.py python3 -B wire/loopback-run.py bun "$RUNNER_TEMP/hairpin-check.js"',
]:
    assert required in linux, required
print("PASS Hairpin occupied-port acceptance: Linux and macOS, native and JS")

http = next(line.strip() for line in workflow.splitlines() if 'echo "http=' in line)
with tempfile.TemporaryDirectory() as tmp:
    output = Path(tmp) / "output"
    for changed, expected in [("http", True), ("bytes\nhttp\nhairpin", True), ("hairpin", False), ("", False)]:
        output.write_text("")
        subprocess.run(
            ["bash", "-e", "-c", http + ' >> "$GITHUB_OUTPUT"'], cwd=root,
            env=dict(os.environ, pkgs=changed, GITHUB_OUTPUT=str(output)), check=True,
        )
        assert output.read_text() == f"http={str(expected).lower()}\n"
job = workflow.split("\n  http-macos:\n", 1)[1].split("\n  http-tls-macos:\n", 1)[0]
for required in [
    "if: needs.changes.outputs.http == 'true'",
    "runs-on: macos-15",
    """test "$(uname -sm)" = 'Darwin arm64'""",
    "test \"$actual\" = \"$EXPECTED_HEAD_SHA\"",
    "bun-version: ${{ env.BUN_VERSION }}",
    "scripts/install-bend.sh",
    "python3 -B scripts/rss-check.py scripts/native-check.sh http",
    "python3 -B http/startup_check.py",
]:
    assert required in job, required
assert job.index("scripts/native-check.sh http") < job.index("python3 -B http/startup_check.py")
assert "http-macos," in gate
assert "needs.http-macos.result" in gate
print("PASS macOS HTTP: selection, package acceptance, startup lanes, memory ceiling, and required gate")

assert "bash http/local-smoke.sh" in job
smoke = workflow.split("\n  smoke:\n", 1)[1].split("\n  gate:\n", 1)[0]
assert "runs-on: ubuntu-latest" in smoke
assert "bash local-smoke.sh" in smoke
assert "bun-version: ${{ env.BUN_VERSION }}" in smoke
local_smoke = (root / "http/local-smoke.sh").read_text()
assert "for lane in native js; do" in local_smoke
assert "runner=(bun)" in local_smoke
for demo in ("demo", "stream_demo", "write_demo"):
    assert f'bend {demo}.bend -o "$work/{demo}$suffix"' in local_smoke
assert "continue-on-error: true" not in job
http_gate = gate.split('case "${{ needs.http-macos.result }}" in', 1)[1].split("esac", 1)[0]
for result, expected in [("success", 0), ("skipped", 0), ("failure", 1), ("cancelled", 1)]:
    script = 'case "$result" in' + http_gate.replace("${{ needs.http-macos.result }}", "$result") + "esac"
    status = subprocess.run(["bash", "-c", script], env=dict(os.environ, result=result), capture_output=True)
    assert status.returncode == expected, (result, status.returncode)
print("PASS macOS HTTP local smokes: shared Linux runner and required failure gate")

wire = next(line.strip() for line in workflow.splitlines() if 'echo "wire=' in line)
with tempfile.TemporaryDirectory() as tmp:
    output = Path(tmp) / "output"
    for changed, expected in [("wire", True), ("bytes\nwire\nhttp", True), ("http", False), ("wireframe", False), ("", False)]:
        output.write_text("")
        subprocess.run(
            ["bash", "-e", "-c", wire + ' >> "$GITHUB_OUTPUT"'], cwd=root,
            env=dict(os.environ, pkgs=changed, GITHUB_OUTPUT=str(output)), check=True,
        )
        assert output.read_text() == f"wire={str(expected).lower()}\n"
assert "wire: ${{ steps.list.outputs.wire }}" in workflow
job = workflow.split("\n  wire-tls-macos:\n", 1)[1].split("\n  hairpin-ca-macos:\n", 1)[0]
for required in [
    "if: needs.changes.outputs.wire == 'true'",
    "runs-on: macos-15",
    "ref: ${{ github.event.pull_request.head.sha || github.sha }}",
    """test "$(uname -sm)" = 'Darwin arm64'""",
    'test "$actual" = "$EXPECTED_HEAD_SHA"',
    "bun-version: ${{ env.BUN_VERSION }}",
    "scripts/install-bend.sh",
    'echo "$(brew --prefix openssl@3)/bin" >> "$GITHUB_PATH"',
    "for s in wire/ca-check.sh wire/mtls-check.sh; do",
    'echo "== $s native"; sh "$s"',
    'echo "== $s js"; sh "$s" js',
]:
    assert required in job, required
assert "wire-tls-macos," in gate
wire_gate = gate.split('case "${{ needs.wire-tls-macos.result }}" in', 1)[1].split("esac", 1)[0]
for result, expected in [("success", 0), ("skipped", 0), ("failure", 1), ("cancelled", 1)]:
    script = 'case "$result" in' + wire_gate.replace("${{ needs.wire-tls-macos.result }}", "$result") + "esac"
    status = subprocess.run(["bash", "-c", script], env=dict(os.environ, result=result), capture_output=True)
    assert status.returncode == expected, (result, status.returncode)
print("PASS macOS Wire TLS: selection, runner/head, pinned tools, four lanes, and required gate")

job = workflow.split("\n  check:\n", 1)[1].split("\n\n", 1)[0]
bun = next(step for step in job.split("      - ") if "uses: oven-sh/setup-bun@v2" in step)
assert "matrix.package == 'dns'" in bun
assert "matrix.package == 'runner'" in bun
assert "bun-version: ${{ env.BUN_VERSION }}" in job
dns = job.split("      - name: Check DNS JavaScript backend\n", 1)[1].split("      - ", 1)[0]
assert "if: matrix.package == 'dns'" in dns
assert 'bend dns/check.bend -o "$RUNNER_TEMP/dns-check.js"' in dns
assert 'bun "$RUNNER_TEMP/dns-check.js"' in dns
assert "continue-on-error" not in dns
assert "||" not in dns
print("PASS DNS JavaScript: Linux package matrix, pinned Bun, compile and run without failure allowance")

stream = next(line.strip() for line in workflow.splitlines() if 'echo "stream=' in line)
with tempfile.TemporaryDirectory() as tmp:
    output = Path(tmp) / "output"
    for changed, expected in [("stream", True), ("bytes\nstream\nhttp", True), ("http", False), ("streaming", False), ("", False)]:
        output.write_text("")
        subprocess.run(
            ["bash", "-e", "-c", stream + ' >> "$GITHUB_OUTPUT"'], cwd=root,
            env=dict(os.environ, pkgs=changed, GITHUB_OUTPUT=str(output)), check=True,
        )
        assert output.read_text() == f"stream={str(expected).lower()}\n"
assert "stream: ${{ steps.list.outputs.stream }}" in workflow
job = workflow.split("\n  stream-live:\n", 1)[1].split("\n  native-macos:\n", 1)[0]
for required in [
    "if: needs.changes.outputs.stream == 'true'",
    "runs-on: ${{ matrix.os }}",
    "os: [ubuntu-latest, macos-15]",
    "fail-fast: false",
    "ref: ${{ github.event.pull_request.head.sha || github.sha }}",
    """test "$(uname -sm)" = 'Darwin arm64'""",
    'test "$actual" = "$EXPECTED_HEAD_SHA"',
    "bun-version: ${{ env.BUN_VERSION }}",
    "scripts/install-bend.sh",
    'echo "$(brew --prefix openssl@3)/bin" >> "$GITHUB_PATH"',
    "python3 -B scripts/rss-check.py python3 -B stream/check.py\n",
    "python3 -B scripts/rss-check.py python3 -B stream/check.py --target js",
]:
    assert required in job, required
assert "continue-on-error" not in job
assert "stream-live," in gate
stream_gate = gate.split('case "${{ needs.stream-live.result }}" in', 1)[1].split("esac", 1)[0]
for result, expected in [("success", 0), ("skipped", 0), ("failure", 1), ("cancelled", 1)]:
    script = 'case "$result" in' + stream_gate.replace("${{ needs.stream-live.result }}", "$result") + "esac"
    status = subprocess.run(["bash", "-c", script], env=dict(os.environ, result=result), capture_output=True)
    assert status.returncode == expected, (result, status.returncode)
print("PASS Stream live: selection, both runners, pinned tools, guarded lanes, and required failure gate")

for name, platform in (("check", "linux"), ("http-macos", "macos")):
    job = workflow.split(f"\n  {name}:\n", 1)[1].split("\n\n", 1)[0]
    outcome = job.split("      - name: Check HTTP response outcomes in native and JS\n", 1)[1].split("      - name:", 1)[0]
    assert "python3 -B http/outcome_check.py" in outcome
    assert "continue-on-error" not in outcome and "||" not in outcome
    assert job.index("http/startup_check.py") < job.index("http/outcome_check.py")
    assert "scripts/install-bend.sh" in job
    assert "bun-version: ${{ env.BUN_VERSION }}" in job
    upload = job.split("      - name: Upload HTTP response outcomes\n", 1)[1].split("      - name:", 1)[0]
    assert "if: always()" in upload
    assert "actions/upload-artifact@v4" in upload
    assert f"name: http-outcomes-{platform}-" in upload
    assert "path: http/outcome_results.json" in upload
    assert "if-no-files-found: error" in upload
    if name == "check":
        assert "if: matrix.package == 'http'" in outcome
        assert "if: always() && matrix.package == 'http'" in upload
        assert "timeout-minutes: ${{ matrix.package == 'http' && 40 || 20 }}" in job
print("PASS HTTP response outcomes: Linux and macOS, pinned tools, failure propagation, and always-uploaded results")
outcome = (root / "http/outcome_check.py").read_text().split("def main():", 1)[1]
assert outcome.index("held_completion(server)") < outcome.index("failed_write(server)")
print("PASS HTTP held completion: sample admission counts before large socket writes exhaust the monitor")
