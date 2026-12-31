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
