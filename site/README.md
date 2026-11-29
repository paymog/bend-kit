# site

The bend-kit website runs at <https://bend-kit.paymahn.workers.dev/>. It is a Camber application with one route per page. `server.bend` serves those routes through Camber's native HTTP transport. The build calls the same application through in-process `dispatch` and writes each response to a file. GitHub Pages remains a static mirror.

| route | page |
|---|---|
| `/` | The package catalog. |
| `/getting-started` | Install Bend, import a hub package, and run a check. |
| `/changelog` | The root `CHANGELOG.md`. |
| `/roadmap` | The root `ROADMAP.md`. |
| `/packages/:name` | The README, the laws from `LAWS.bend`, and the tables from `bench/README.md`. |
| `/packages/:name/README.md` | The raw README. |
| `/llms.txt` | The agent index. |

`playground/` is a static page that runs the `markdown` package in the browser. `python3 site/playground/build.py OUT` builds its JavaScript. The build exports only `render` from the generated Bend module before bundling. Bend 2.0.40 otherwise exports every imported definition, which keeps unused Unicode tables and Base helpers in the bundle. The build rejects an unexpected export format.

```sh
site/build.sh                                            # writes site/dist for the live URL
site/build.sh /tmp/site http://127.0.0.1:8000 && \
  python3 -m http.server 8000 -d /tmp/site               # local preview
```

The site imports sibling packages by relative path, so it always builds against `main`. It is not a package: `scripts/packages.sh` does not list it, and nothing publishes it to the hub. `.github/workflows/site.yml` builds it on each pull request and deploys it to GitHub Pages on each push to `main`.

The shared loader uses Python 3's standard library to add heading IDs and resolve README links before it builds the application. This runs at startup, not on each request. Both entry points render the same prepared Markdown and templates. Links to package READMEs stay on the site. Other relative links point to GitHub. Benchmark headings use a `bench-` prefix to keep their IDs separate from README headings. Run `python3 -m unittest discover -s site -p 'test_*.py'` to check this step.

The three documentation pages use the same Markdown renderer and layout as the package pages. Edit `site/getting-started.md` for the guide. The changelog and roadmap read the root files at build time. `site/build.sh` checks the generated documentation pages before it finishes.

## Native server

Run these commands from the repository root:

```sh
site/build.sh && \
  bend site/server.bend -o site/out/server && \
  site/out/server +RTS --threads 1 --gpu off -RTS 8080 . https://bend-kit.paymahn.workers.dev $(scripts/packages.sh)
```

The server binds all interfaces. In a container, expose port 8080 only through the HTTPS gateway. It registers only the page routes, the style sheet, and the files in the built playground directory. It does not map arbitrary request paths to files. Assets have a 32 MiB limit. Successful responses use their media type and `Cache-Control: public, max-age=300`.

With the server running, compare every page, raw README, and asset with the final static files. The check also covers trailing slashes, HEAD, missing paths, and unsupported methods:

```sh
python3 site/live_check.py site/dist http://127.0.0.1:8080
```

The check identifies itself as `bend-kit-parity/1.0`; Cloudflare can reject the default Python client identity. It checks HEAD media types and caching. If the proxy sends a representation length, it must match. Cloudflare can omit that optional HEAD header.

## Cloudflare deployment

The dedicated `bend-kit` Worker forwards HTTPS requests to one native container. The container runs as an unprivileged user without outbound Internet access. It sleeps after ten idle minutes. The next request starts it again. The gateway does not render pages.

The Dockerfile uses the same checksum-pinned Bend 2.0.40 installer as CI. Build the image on Linux x86-64. The compiler's bundled Bun can crash when an ARM host emulates x86 without AVX. To use a native GitHub runner instead:

```sh
gh workflow run site.yml --ref YOUR_BRANCH -f build-container=true
```

After that run passes, download its image, load it, and deploy with the personal Cloudflare login:

```sh
gh run download RUN_ID -n bend-kit-site-image -D /tmp/bend-kit-image && \
  docker load -i /tmp/bend-kit-image/bend-kit-site.tar.gz && \
  cd site/deploy && \
  npm ci --ignore-scripts && \
  npx wrangler containers push bend-kit-site:ci && \
  npx wrangler deploy
```

The container registry tag is `bend-kit-site:ci`. Deploy only an image from the commit that passed CI. No Cloudflare credential is stored in the repository or GitHub Actions. GitHub Pages remains available while this manual deployment runs.

After the container becomes ready, run the same parity check against HTTPS. Build the comparison files from the same commit and base URL as the image:

```sh
python3 site/live_check.py site/dist https://bend-kit.paymahn.workers.dev
```

## Playground bundle benchmark

Measured on 2026-11-28 with Bend 2.0.40, Python 3.14.6, and Brave's Chromium 158.0.8127.42, on macOS arm64 with an Apple M4 Pro and 48 GB RAM. The input is the unchanged initial playground text.

| metric | direct Bend HTML build | renderer-only exports |
|---|---:|---:|
| JavaScript bytes, minified | 2,571,142 | 801,870 |
| JavaScript bytes, gzip | 268,438 | 119,130 |
| First rendered preview, median ms | 97.0 | 57.8 |
| First preview animation frame, median ms | 97.7 | 62.7 |

The JavaScript is 68.8% smaller before compression and 55.6% smaller with gzip. No Unicode data used by Markdown was removed. The 652 CommonMark inputs and five extra Unicode, entity, safe-mode, and GFM inputs produced identical HTML in both browser builds.

The unminified module contains 2,861,117 bytes of Unicode table functions: general categories 874,263; combining classes 126,539; decomposition 499,315; composition 422,127; case folding 487,087; and grapheme breaks 451,786. Case folding alone is not the cause. The default export object retains all these functions, including normalization and grapheme operations that Markdown does not call. Restricting that object lets the existing bundler remove unreachable code. Smaller Unicode tables or lazy loading are not needed for this reduction.

Build and serve both variants from the repository root:

```sh
bend site/playground/index.html -o /tmp/bend-playground-before && \
  python3 site/playground/build.py /tmp/bend-playground-after && \
  python3 -m http.server 8000 --bind 127.0.0.1 --directory /tmp
```

Measure `/bend-playground-before/` and `/bend-playground-after/` in the same browser tab with the cache disabled and no CPU or network throttle. Alternate the two URLs. Discard one warm-up navigation per URL, then take ten samples per URL. Timing starts at navigation, not at the renderer call. Install this observer before page scripts run, for example with Puppeteer's `evaluateOnNewDocument`:

```js
const observer = new MutationObserver(() => {
  if (document.getElementById("out")?.firstChild) {
    observer.disconnect();
    window.playgroundReady = performance.now();
    requestAnimationFrame(() => { window.playgroundFrame = performance.now(); });
  }
});
observer.observe(document, {childList: true, subtree: true});
```

Read the two timing values after `playgroundFrame` is set. The frame callback is a pre-paint proxy, not a claim about display presentation. These local measurements include HTML, JavaScript, and CSS loading; they do not predict a cold Internet load. Gzip sizes use Python's `gzip.compress(data, mtime=0)`.

Raw ready-time samples in milliseconds:

- Before: 96.9, 94.4, 89.4, 157.8, 97.1, 88.1, 111.8, 109.9, 96.4, 106.4.
- After: 55.6, 58.6, 57.1, 56.0, 68.3, 54.2, 58.5, 72.1, 56.5, 111.7.

Raw frame-time samples in milliseconds:

- Before: 97.6, 97.4, 90.0, 158.5, 97.8, 95.7, 113.6, 118.6, 97.0, 112.2.
- After: 62.4, 63.0, 62.0, 66.0, 72.7, 54.7, 61.9, 79.6, 61.6, 121.7.
