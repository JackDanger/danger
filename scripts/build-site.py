#!/usr/bin/env python3
"""Generate the Danger Ports GitHub Pages site from site/data/*.json.

Usage:
  python3 scripts/build-site.py           # regenerate site/index.html and site/<slug>/index.html
  python3 scripts/build-site.py --check   # exit non-zero if generated output differs from disk
"""

from __future__ import annotations

import argparse
import html
import json
import pathlib
import sys
from typing import Any

ROOT = pathlib.Path(__file__).resolve().parent.parent
SITE_DIR = ROOT / "site"
DATA_DIR = SITE_DIR / "data"


def pct_delta(val: float, base: float) -> float:
    return (val - base) / base * 100.0


def fmt_pct(p: float) -> str:
    return f"{p:+.1f}%"


def fmt_sec(v: float | None, unit: str = "s") -> str:
    if v is None:
        return "—"
    return f"{v:.3f} {unit}"


def short_sha(sha: str) -> str:
    return sha[:10]


def branch_url(port: dict[str, Any], key: str) -> str:
    return f"{port['repo']}/tree/{port['branches'][key]['sha']}"


def compute_stats(port: dict[str, Any]) -> dict[str, Any]:
    total = 0
    won_c = 0
    won_rust = 0
    best_vs_c = 0.0
    best_vs_rust = 0.0
    for arch in port["architectures"]:
        for w in arch["workloads"]:
            total += 1
            dg = w["danger"]
            c = w.get("c")
            rust = w.get("rust")
            if c is not None:
                d = pct_delta(dg, c)
                if dg < c:
                    won_c += 1
                if d < best_vs_c:
                    best_vs_c = d
            if rust is not None:
                d = pct_delta(dg, rust)
                if dg < rust:
                    won_rust += 1
                if d < best_vs_rust:
                    best_vs_rust = d
    return {
        "total": total,
        "won_all": min(won_c, won_rust),
        "best_vs_c": best_vs_c,
        "best_vs_rust": best_vs_rust,
    }


def render_nav(ports: list[dict[str, Any]], active_slug: str | None, depth: int) -> str:
    prefix = "./" if depth == 0 else "../"
    links = [f'<a{" class=\"active\"" if active_slug is None else ""} href="{prefix}">All Ports</a>']
    for p in ports:
        if p.get("status") != "live":
            continue
        href = f"./{p['slug']}/" if depth == 0 else (f"./" if p["slug"] == active_slug else f"../{p['slug']}/")
        cls = ' class="active"' if p["slug"] == active_slug else ""
        links.append(f'<a{cls} href="{href}">{html.escape(p["name"])}</a>')
    links.append('<a href="https://github.com/JackDanger/danger">Danger</a>')
    return "\n        ".join(links)


def render_hub(ports: list[dict[str, Any]]) -> str:
    live_ports = [p for p in ports if p.get("status") == "live"]
    primary = live_ports[0] if live_ports else None
    pstats = compute_stats(primary) if primary else None

    cards: list[str] = []
    for p in ports:
        name = html.escape(p["name"])
        summary = p.get("card_summary", "")
        if p.get("status") == "live":
            sha = p["branches"]["danger"]["sha"]
            st = compute_stats(p)
            rust_gain = abs(st["best_vs_rust"])
            c_gain = abs(st["best_vs_c"])
            cards.append(
                f"""        <article class="port-card featured">
          <span class="badge live">LIVE</span>
          <h2 style="margin:0;">{name}</h2>
          <div class="card-metrics">
            <span class="card-metric">Up to {rust_gain:.1f}% faster than Rust</span>
            <span class="card-metric">Up to {c_gain:.1f}% faster than C</span>
          </div>
          <p style="margin:0;color:var(--muted);">
            {summary}
          </p>
          <div class="cta-row">
            <a class="btn primary" href="./{p['slug']}/">See the numbers →</a>
            <a class="btn" href="{branch_url(p, 'danger')}">danger @ {short_sha(sha)}</a>
          </div>
        </article>"""
            )
        else:
            cards.append(
                f"""        <article class="port-card upcoming">
          <span class="badge next">UP NEXT</span>
          <h2 style="margin:0;">{name}</h2>
          <p style="margin:0;color:var(--muted);">
            {summary}
          </p>
        </article>"""
            )

    hero_kpis = ""
    if primary and pstats:
        pname = html.escape(primary["name"])
        pslug = primary["slug"]
        rust_gain = abs(pstats["best_vs_rust"])
        c_gain = abs(pstats["best_vs_c"])
        models = html.escape(str(primary.get("models_proved", "")))
        hero_kpis = f"""      <div class="kpi-strip">
        <a class="kpi win" href="./{pslug}/#benchmarks" style="text-decoration:none;">
          <span class="kpi-val">-{rust_gain:.1f}%</span>
          <span class="kpi-lbl">faster than Rust on {pname}</span>
        </a>
        <a class="kpi win" href="./{pslug}/#benchmarks" style="text-decoration:none;">
          <span class="kpi-val">-{c_gain:.1f}%</span>
          <span class="kpi-lbl">faster than Stock C on {pname}</span>
        </a>
        <a class="kpi" href="./{pslug}/#evidence" style="text-decoration:none;">
          <span class="kpi-val">{models}</span>
          <span class="kpi-lbl">concurrency models proved</span>
        </a>
      </div>"""

    prompt_text = "Use JackDanger/danger to fix the concurrency issues in any of the programs I work on"
    nav = render_nav(ports, active_slug=None, depth=0)
    cards_html = "\n\n".join(cards)
    return f"""<!doctype html>
<html lang="en">
<head>
  <meta charset="utf-8" />
  <meta name="viewport" content="width=device-width, initial-scale=1" />
  <title>Danger Ports — Faster than Rust. Faster than C.</title>
  <link rel="stylesheet" href="./style.css" />
</head>
<body>
  <header class="topbar">
    <div class="topbar-inner">
      <a class="brand" href="./"><span class="brand-dot"></span>Danger Ports</a>
      <nav class="nav">
        {nav}
      </nav>
    </div>
  </header>

  <main class="container">
    <div class="prompt-banner">
      <div class="prompt-label">Paste this into your coding agent · <a href="https://github.com/JackDanger/danger/blob/main/docs/agent-quickstart.md">Agent quickstart →</a></div>
      <div class="prompt-row">
        <div class="prompt-text" id="agent-prompt">{html.escape(prompt_text)}</div>
        <button class="copy-btn" type="button" id="copy-prompt-btn">Copy prompt</button>
      </div>
    </div>

    <section class="hero">
      <span class="eyebrow">Formally proved · Compiled to native <a href="https://github.com/JackDanger/danger/tree/main/rattle/rattle/tools/mir-llvm" style="color:inherit;text-decoration:underline;">LLVM</a></span>
      <h1>Faster than Rust. Faster than C.</h1>
      <p class="lead">
        Real C programs ported to <a href="https://github.com/JackDanger/danger">Danger</a>,
        exhaustively checked for concurrency bugs, and benchmarked head-to-head against
        stock C, cross-LTO <a href="https://www.rust-lang.org/">Rust</a>, and
        <a href="https://github.com/JackDanger/danger/tree/main/rattle">Rattle</a> on ARM, Intel, and AMD.
      </p>
{hero_kpis}
      <div class="cta-row">
        <a class="btn primary" href="https://github.com/JackDanger/danger/blob/main/docs/tutorial.md">Try the 30-second demo →</a>
        <a class="btn" href="https://github.com/JackDanger/danger/blob/main/examples/bank.dg">See a tiny race-checking demo (bank.dg)</a>
        <a class="btn" href="https://github.com/JackDanger/danger/tree/main/examples">All runnable examples</a>
        <a class="btn" href="https://github.com/JackDanger/danger/blob/main/docs/installation.md">Install Danger</a>
      </div>
    </section>

    <section>
      <div class="ports-grid">
{cards_html}
      </div>
    </section>
  </main>

  <script>
    (function () {{
      var btn = document.getElementById('copy-prompt-btn');
      var txt = document.getElementById('agent-prompt');
      if (!btn || !txt) return;
      btn.addEventListener('click', function () {{
        var val = txt.textContent.trim();
        function done() {{
          btn.textContent = 'Copied ✓';
          btn.classList.add('copied');
          setTimeout(function () {{
            btn.textContent = 'Copy prompt';
            btn.classList.remove('copied');
          }}, 1800);
        }}
        if (navigator.clipboard && navigator.clipboard.writeText) {{
          navigator.clipboard.writeText(val).then(done);
        }} else {{
          var ta = document.createElement('textarea');
          ta.value = val;
          document.body.appendChild(ta);
          ta.select();
          document.execCommand('copy');
          document.body.removeChild(ta);
          done();
        }}
      }});
    }})();
  </script>
</body>
</html>
"""


def render_methodology(port: dict[str, Any]) -> str:
    meth = port.get("methodology")
    if not meth:
        return ""
    heading = html.escape(meth.get("heading", "How we ran it & full details"))
    intro = meth.get("intro", "")
    intro_html = f'\n      <p class="section-sub">\n        {intro}\n      </p>' if intro else ""
    cards: list[str] = []
    for group in meth.get("groups", []):
        title = html.escape(group["title"])
        items_html: list[str] = []
        for item in group.get("items", []):
            items_html.append(
                f"""          <div class="method-item">
            <dt>{item['label']}</dt>
            <dd>{item['text']}</dd>
          </div>"""
            )
        dl_body = "\n".join(items_html)
        cards.append(
            f"""        <div class="method-card">
          <h3>{title}</h3>
          <dl class="method-list">
{dl_body}
          </dl>
        </div>"""
        )
    cards_html = "\n".join(cards)
    return f"""
    <section id="methodology" class="methodology">
      <h2>{heading}</h2>{intro_html}
      <div class="method-cards">
{cards_html}
      </div>
    </section>
"""


def render_race_card(port: dict[str, Any]) -> str:
    race = port["featured_race"]
    unit = race.get("unit", "s")
    w = port["architectures"][race["arch_index"]]["workloads"][race["workload_index"]]
    entries = [
        ("Danger", w["danger"], True),
        ("Stock C", w.get("c"), False),
        ("Rust", w.get("rust"), False),
        ("Rattle", w.get("rattle"), False),
    ]
    present = [(lbl, val, win) for lbl, val, win in entries if val is not None]
    mx = max(val for _, val, _ in present)
    rows: list[str] = []
    for lbl, val, is_winner in present:
        pct = val / mx * 100.0
        cls = "race-row winner" if is_winner else "race-row"
        rows.append(
            f"""        <div class="{cls}">
          <span class="race-label">{lbl}</span>
          <div class="race-track"><div class="race-fill" style="width: {pct:.1f}%"></div></div>
          <span class="race-val">{fmt_sec(val, unit)}</span>
        </div>"""
        )
    rows_html = "\n".join(rows)
    return f"""      <div class="race-card">
        <div class="race-head">
          <strong>{race['title']}</strong>
          <span>shorter is faster</span>
        </div>
{rows_html}
      </div>"""


def render_port(port: dict[str, Any], all_ports: list[dict[str, Any]]) -> str:
    stats = compute_stats(port)
    unit = port.get("featured_race", {}).get("unit", "s")
    nav = render_nav(all_ports, active_slug=port["slug"], depth=1)

    ctas = []
    for idx, key in enumerate(("danger", "rust", "rattle", "c")):
        if key not in port["branches"]:
            continue
        b = port["branches"][key]
        cls = "btn primary" if idx == 0 else "btn"
        ctas.append(
            f'        <a class="{cls}" href="{branch_url(port, key)}">{html.escape(b["label"])} · <code>{short_sha(b["sha"])}</code></a>'
        )
    ctas_html = "\n".join(ctas)

    arch_sections: list[str] = []
    for arch in port["architectures"]:
        ws = arch["workloads"]
        best_c = min(pct_delta(w["danger"], w["c"]) for w in ws if w.get("c") is not None)
        best_r = min(pct_delta(w["danger"], w["rust"]) for w in ws if w.get("rust") is not None)
        wins = sum(1 for w in ws if w["danger"] < w["c"] and (w.get("rust") is None or w["danger"] < w["rust"]))
        summary = f"Danger wins {wins}/{len(ws)} · up to {abs(best_c):.1f}% faster than C, {abs(best_r):.1f}% faster than Rust"

        trows: list[str] = []
        for w in ws:
            dg = w["danger"]
            pills = []
            if w.get("c") is not None:
                pills.append(f'<span class="delta-pill">{fmt_pct(pct_delta(dg, w["c"]))} vs C</span>')
            if w.get("rust") is not None:
                d_rust = pct_delta(dg, w["rust"])
                pill_cls = "delta-pill rust" if d_rust <= 0 else "delta-pill slower"
                pills.append(f'<span class="{pill_cls}">{fmt_pct(d_rust)} vs Rust</span>')
            rattle_cell = (
                '<td class="num tie">—</td>'
                if w.get("rattle") is None
                else f'<td class="num dim">{fmt_sec(w["rattle"], unit)}</td>'
            )
            trows.append(
                f"""            <tr>
              <td><code>{html.escape(w['code'])}</code> {html.escape(w['desc'])}</td>
              <td class="num win col-danger">{fmt_sec(dg, unit)} {''.join(pills)}</td>
              <td class="num dim">{fmt_sec(w.get('c'), unit)}</td>
              <td class="num dim">{fmt_sec(w.get('rust'), unit)}</td>
              {rattle_cell}
            </tr>"""
            )
        trows_html = "\n".join(trows)
        arch_sections.append(
            f"""      <div class="arch-header">
        <h3>{html.escape(arch['name'])}</h3>
        <span class="arch-summary">{summary}</span>
      </div>
      <div class="table-wrap">
        <table>
          <thead>
            <tr>
              <th>Workload</th>
              <th class="num col-danger"><a href="{branch_url(port, 'danger')}">Danger</a></th>
              <th class="num"><a href="{branch_url(port, 'c')}">Stock C</a></th>
              <th class="num"><a href="{branch_url(port, 'rust')}">Rust</a></th>
              <th class="num"><a href="{branch_url(port, 'rattle')}">Rattle</a></th>
            </tr>
          </thead>
          <tbody>
{trows_html}
          </tbody>
        </table>
      </div>"""
        )
    arches_html = "\n\n".join(arch_sections)

    ev_rows = []
    for ev in port["evidence"]:
        ev_rows.append(
            f"""            <tr>
              <td>{ev['what']}</td>
              <td><a href="{ev['href']}"><code>{html.escape(ev['label'])}</code></a></td>
            </tr>"""
        )
    ev_html = "\n".join(ev_rows)

    methodology_html = render_methodology(port)

    race_html = render_race_card(port)
    models_label = port.get("models_proved", "")
    kpi3_sub = f"Won · {models_label} models proved" if models_label else "Workloads won"

    return f"""<!doctype html>
<html lang="en">
<head>
  <meta charset="utf-8" />
  <meta name="viewport" content="width=device-width, initial-scale=1" />
  <title>{html.escape(port['name'])} in Danger</title>
  <link rel="stylesheet" href="../style.css" />
</head>
<body>
  <header class="topbar">
    <div class="topbar-inner">
      <a class="brand" href="../"><span class="brand-dot"></span>Danger / {html.escape(port['name'])}</a>
      <nav class="nav">
        {nav}
      </nav>
    </div>
  </header>

  <main class="container">
    <section class="hero">
      <span class="eyebrow">{html.escape(port['eyebrow'])}</span>
      <h1>{html.escape(port['headline'])}</h1>
      <p class="lead">
        {port['lead']}
      </p>

      <div class="kpi-strip">
        <div class="kpi">
          <div class="kpi-num">{fmt_pct(stats['best_vs_rust'])}</div>
          <div class="kpi-sub">vs Rust (<code>-O3</code> LTO)</div>
        </div>
        <div class="kpi">
          <div class="kpi-num">{fmt_pct(stats['best_vs_c'])}</div>
          <div class="kpi-sub">vs Stock {html.escape(port['name'])} C</div>
        </div>
        <div class="kpi">
          <div class="kpi-num">{stats['won_all']} / {stats['total']}</div>
          <div class="kpi-sub">{kpi3_sub}</div>
        </div>
      </div>

{race_html}

      <div class="cta-row">
{ctas_html}
      </div>
    </section>

    <section>
      <h2>{port['benchmarks_heading']}</h2>
      <p class="section-sub">
        {port['benchmarks_sub']}
      </p>

{arches_html}
    </section>

    <section>
      <h2>Evidence</h2>
      <div class="table-wrap">
        <table>
          <thead>
            <tr>
              <th>What</th>
              <th>Link</th>
            </tr>
          </thead>
          <tbody>
{ev_html}
          </tbody>
        </table>
      </div>
    </section>
{methodology_html}
    <footer>
      <span><a href="../">← All Ports</a></span>
      <span><a href="https://github.com/JackDanger/danger">JackDanger/danger</a></span>
    </footer>
  </main>
</body>
</html>
"""


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--check", action="store_true", help="Fail if generated HTML differs from disk")
    args = ap.parse_args()

    ports = [json.loads(p.read_text()) for p in sorted(DATA_DIR.glob("*.json"))]
    ports.sort(key=lambda p: (p.get("order", 999), p["slug"]))

    outputs: dict[pathlib.Path, str] = {
        SITE_DIR / "index.html": render_hub(ports),
    }
    for p in ports:
        if p.get("status") == "live":
            outputs[SITE_DIR / p["slug"] / "index.html"] = render_port(p, ports)

    stale = False
    for path, content in outputs.items():
        if args.check:
            cur = path.read_text() if path.exists() else ""
            if cur != content:
                print(f"STALE: {path.relative_to(ROOT)}", file=sys.stderr)
                stale = True
        else:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(content)
            print(f"wrote {path.relative_to(ROOT)}")

    return 1 if stale else 0


if __name__ == "__main__":
    raise SystemExit(main())
