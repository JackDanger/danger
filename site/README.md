# Danger Ports GitHub Pages

This directory is deployed to <https://jackdanger.github.io/danger/> by `.github/workflows/pages.yml`.

## Adding a new port page (e.g., PostgreSQL)

1. Edit (or create) `site/data/<slug>.json` using `site/data/sqlite.json` as the template, and set `"status": "live"`.
2. Run:
   ```sh
   python3 scripts/build-site.py
   ```
   This regenerates `site/index.html` and `site/<slug>/index.html`, automatically calculating all `% vs C` and `% vs Rust` delta pills, win counts, headline KPIs, and normalized bar widths.
3. Verify nothing is stale:
   ```sh
   python3 scripts/build-site.py --check
   ```
4. Commit `site/data/<slug>.json` and the generated HTML, then push to `main`. GitHub Actions will automatically build and deploy the updated site.

## Optional `methodology` block

Any `site/data/<slug>.json` can include an optional `"methodology"` object to render a structured **"How we ran it & full details"** section below the Evidence table:

```json
"methodology": {
  "heading": "How we ran it & full details",
  "intro": "Short overview of the benchmark environment and verification.",
  "groups": [
    {
      "title": "Machines & exact toolchains",
      "items": [
        { "label": "ARM Mac", "text": "Hardware, OS, compiler flags, and versions." }
      ]
    }
  ]
}
```

`heading` and `intro` are optional (`heading` defaults to `"How we ran it & full details"`). `label`, `text`, and `intro` accept inline HTML (such as `<code>` tags).
