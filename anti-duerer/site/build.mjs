#!/usr/bin/env node
import fs from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";
import MarkdownIt from "markdown-it";
import katex from "katex";

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const REPO_ROOT = path.resolve(__dirname, "..");
const OUT_DIR = path.join(REPO_ROOT, "_site");

const GITHUB_REPO = "https://github.com/akopjan/anti-duerer";
const PAGES_BASE = "https://akopjan.github.io/anti-duerer/";

function katexPlugin(md) {
  md.inline.ruler.after("escape", "math_inline", (state, silent) => {
    const start = state.pos;
    if (state.src[start] !== "$") return false;
    if (state.src[start + 1] === "$") return false;
    if (start + 1 >= state.posMax || /\s/.test(state.src[start + 1])) return false;

    let match = start + 1;
    while (match < state.posMax) {
      if (state.src[match] === "\\") {
        match += 2;
        continue;
      }
      if (state.src[match] === "$") break;
      match++;
    }
    if (match >= state.posMax) return false;
    if (/\s/.test(state.src[match - 1])) return false;
    if (match + 1 < state.posMax && /[0-9]/.test(state.src[match + 1])) return false;

    const content = state.src.slice(start + 1, match);
    if (!content.trim()) return false;

    if (!silent) {
      const token = state.push("math_inline", "math", 0);
      token.markup = "$";
      token.content = content;
    }
    state.pos = match + 1;
    return true;
  });

  md.block.ruler.after("blockquote", "math_block", (state, startLine, endLine, silent) => {
    let pos = state.bMarks[startLine] + state.tShift[startLine];
    let max = state.eMarks[startLine];
    if (pos + 2 > max || state.src.slice(pos, pos + 2) !== "$$") return false;

    pos += 2;
    let firstLine = state.src.slice(pos, max);
    if (silent) return true;

    let nextLine = startLine;
    let content = "";
    if (firstLine.trim().endsWith("$$")) {
      content = firstLine.trim().slice(0, -2);
    } else {
      const lines = [firstLine];
      let found = false;
      for (nextLine = startLine + 1; nextLine < endLine; nextLine++) {
        const lpos = state.bMarks[nextLine] + state.tShift[nextLine];
        const lmax = state.eMarks[nextLine];
        const line = state.src.slice(lpos, lmax);
        if (line.trim().endsWith("$$")) {
          lines.push(line.trim().slice(0, -2));
          found = true;
          break;
        }
        lines.push(line);
      }
      if (!found) return false;
      content = lines.join("\n");
    }

    state.line = nextLine + 1;
    const token = state.push("math_block", "math", 0);
    token.block = true;
    token.content = content.trim();
    token.map = [startLine, state.line];
    token.markup = "$$";
    return true;
  });

  md.renderer.rules.math_inline = (tokens, idx) =>
    katex.renderToString(tokens[idx].content, {
      throwOnError: true,
      displayMode: false,
      strict: "warn",
    });

  md.renderer.rules.math_block = (tokens, idx) =>
    `<div class="math-block">${katex.renderToString(tokens[idx].content, {
      throwOnError: true,
      displayMode: true,
      strict: "warn",
    })}</div>\n`;
}

function slugify(text) {
  return text
    .toLowerCase()
    .replace(/<[^>]+>/g, "")
    .replace(/&amp;/g, "")
    .replace(/&[a-z]+;/g, "")
    .replace(/[^\w\s-]/g, "")
    .trim()
    .replace(/\s+/g, "-");
}

function addHeadingIds(html) {
  const seen = new Map();
  return html.replace(/<(h[1-6])>([\s\S]*?)<\/\1>/g, (full, tag, inner) => {
    let id = slugify(inner);
    if (!id) return full;
    const count = seen.get(id) ?? 0;
    seen.set(id, count + 1);
    if (count > 0) id = `${id}-${count}`;
    return `<${tag} id="${id}">${inner}</${tag}>`;
  });
}

function rewriteLinksForPages(html) {
  html = html.replace(
    `<a href="${PAGES_BASE}"><strong>Web Page</strong></a>`,
    `<a href="${GITHUB_REPO}"><strong>GitHub Repository</strong></a>`
  );
  html = html.replaceAll(`href="${PAGES_BASE}`, 'href="');

  const dirLinks = ["figures/", "figures/examples/", "site/", "AntiDurer/", "FlatDurer/", "Durer/", "verification/", "scripts/"];
  for (const dir of dirLinks) {
    html = html.replaceAll(`href="${dir}"`, `href="${GITHUB_REPO}/tree/main/${dir}"`);
  }

  for (const doc of ["PROOF.md", "REFERENCES.md", "VERIFICATION.md"]) {
    html = html.replaceAll(`href="${doc}"`, `href="${GITHUB_REPO}/blob/main/${doc}"`);
  }
  html = html.replace(
    /href="([A-Za-z0-9_/-]+\.lean)"/g,
    `href="${GITHUB_REPO}/blob/main/$1"`
  );

  html = html.replace(/<table>/g, '<div class="table-wrap"><table>');
  html = html.replace(/<\/table>/g, "</table></div>");
  return html;
}

function buildHtml(bodyHtml) {
  return `<!DOCTYPE html>
<html lang="en">
<head>
  <meta charset="utf-8">
  <meta name="viewport" content="width=device-width, initial-scale=1">
  <title>The Anti-Dürer Theorem</title>
  <link rel="stylesheet" href="vendor/katex/katex.min.css">
  <style>
    :root {
      color-scheme: light dark;
      --bg: #ffffff;
      --surface: #f8fafc;
      --border: #e2e8f0;
      --text: #0f172a;
      --muted: #475569;
      --accent: #0369a1;
      --accent-hover: #075985;
      --btn-bg: #0369a1;
      --btn-hover: #075985;
      --code-bg: #f1f5f9;
      --topbar-bg: rgba(255, 255, 255, 0.94);
      --fig-bg: #ffffff;
      --fig-filter: none;
    }
    @media (prefers-color-scheme: dark) {
      :root {
        --bg: #0d1117;
        --surface: #161b22;
        --border: #30363d;
        --text: #e6edf3;
        --muted: #9198a1;
        --accent: #58a6ff;
        --accent-hover: #79c0ff;
        --btn-bg: #1f6feb;
        --btn-hover: #388bfd;
        --code-bg: #1f242c;
        --topbar-bg: rgba(13, 17, 23, 0.92);
        --fig-bg: #ffffff;
        --fig-filter: brightness(0.95) contrast(1.02);
      }
    }
    * { box-sizing: border-box; }
    body {
      margin: 0;
      font-family: -apple-system, BlinkMacSystemFont, "Segoe UI", Roboto, "Helvetica Neue", Arial, sans-serif;
      color: var(--text);
      background: var(--bg);
      line-height: 1.65;
      font-size: 16px;
    }
    .topbar {
      position: sticky;
      top: 0;
      z-index: 20;
      background: var(--topbar-bg);
      backdrop-filter: blur(8px);
      border-bottom: 1px solid var(--border);
    }
    .topbar-inner {
      max-width: 1180px;
      margin: 0 auto;
      padding: 0.65rem 1.25rem;
      display: flex;
      flex-wrap: wrap;
      align-items: center;
      justify-content: space-between;
      gap: 0.75rem;
    }
    .brand {
      font-weight: 700;
      color: var(--text);
      text-decoration: none;
      font-size: 0.98rem;
      letter-spacing: -0.01em;
    }
    .nav {
      display: flex;
      flex-wrap: wrap;
      align-items: center;
      gap: 1.1rem;
      font-size: 0.9rem;
    }
    .nav a { color: var(--muted); text-decoration: none; font-weight: 500; }
    .nav a:hover { color: var(--accent); }
    .nav a.btn-viewer {
      background: var(--btn-bg);
      color: #fff;
      padding: 0.32rem 0.75rem;
      border-radius: 6px;
    }
    .nav a.btn-viewer:hover { background: var(--btn-hover); color: #fff; }
    main { max-width: 1180px; margin: 0 auto; padding: 2rem 1.25rem 4rem; }
    h1, h2, h3 { scroll-margin-top: 4.25rem; }
    h1 { font-size: 2rem; line-height: 1.22; margin: 0 0 1.15rem; }
    h2 { font-size: 1.42rem; margin: 2.1rem 0 0.85rem; padding-bottom: 0.35rem; border-bottom: 1px solid var(--border); }
    h3 { font-size: 1.14rem; margin: 1.55rem 0 0.55rem; }
    a { color: var(--accent); text-decoration: none; }
    a:hover { color: var(--accent-hover); text-decoration: underline; }
    img {
      max-width: 100%;
      height: auto;
      display: block;
      margin: 0.9rem auto 1.4rem;
      background: var(--fig-bg);
      filter: var(--fig-filter);
      border: 1px solid var(--border);
      border-radius: 8px;
      padding: 6px;
    }
    code {
      font-family: ui-monospace, SFMono-Regular, Menlo, Consolas, monospace;
      font-size: 0.9em;
      background: var(--code-bg);
      padding: 0.12em 0.35em;
      border-radius: 4px;
    }
    blockquote {
      margin: 1rem 0;
      padding: 0.3rem 1rem;
      border-left: 3px solid var(--accent);
      color: var(--muted);
    }
    .table-wrap { overflow-x: auto; margin: 1rem 0; border: 1px solid var(--border); border-radius: 8px; }
    table { width: 100%; border-collapse: collapse; font-size: 0.92rem; }
    th, td { padding: 0.55rem 0.7rem; border-bottom: 1px solid var(--border); }
    th { background: var(--surface); text-align: left; }
    footer {
      max-width: 1180px;
      margin: 0 auto;
      padding: 1.5rem 1.25rem 2.5rem;
      border-top: 1px solid var(--border);
      color: var(--muted);
      font-size: 0.86rem;
      display: flex;
      flex-wrap: wrap;
      justify-content: space-between;
      gap: 0.5rem;
    }
  </style>
</head>
<body>
  <header class="topbar">
    <div class="topbar-inner">
      <a class="brand" href="#">The Anti-Dürer Theorem</a>
      <nav class="nav">
        <a href="#examples">Examples</a>
        <a href="#repository">Repository</a>
        <a href="${GITHUB_REPO}">GitHub</a>
        <a class="btn-viewer" href="viewer/">3D Viewer</a>
      </nav>
    </div>
  </header>
  <main>
${bodyHtml}
  </main>
  <footer>
    <span>Built statically from <code>README.md</code> with KaTeX.</span>
    <span><a href="${GITHUB_REPO}">akopjan/anti-duerer</a> &middot; <a href="viewer/">Interactive 3D Viewer</a></span>
  </footer>
</body>
</html>
`;
}

function copyDir(src, dst) {
  if (!fs.existsSync(src)) return;
  fs.mkdirSync(dst, { recursive: true });
  for (const entry of fs.readdirSync(src, { withFileTypes: true })) {
    const s = path.join(src, entry.name);
    const d = path.join(dst, entry.name);
    if (entry.isDirectory()) copyDir(s, d);
    else fs.copyFileSync(s, d);
  }
}

function main() {
  fs.mkdirSync(OUT_DIR, { recursive: true });

  const md = new MarkdownIt({ html: true, linkify: false, typographer: false });
  md.use(katexPlugin);

  const readmeSrc = fs.readFileSync(path.join(REPO_ROOT, "README.md"), "utf8");
  let rendered = md.render(readmeSrc);
  rendered = addHeadingIds(rendered);
  rendered = rewriteLinksForPages(rendered);

  fs.writeFileSync(path.join(OUT_DIR, "index.html"), buildHtml(rendered), "utf8");
  fs.writeFileSync(path.join(OUT_DIR, ".nojekyll"), "", "utf8");

  copyDir(path.join(REPO_ROOT, "figures"), path.join(OUT_DIR, "figures"));
  copyDir(path.join(__dirname, "viewer"), path.join(OUT_DIR, "viewer"));

  const katexDist = path.join(__dirname, "node_modules", "katex", "dist");
  fs.mkdirSync(path.join(OUT_DIR, "vendor", "katex"), { recursive: true });
  fs.copyFileSync(path.join(katexDist, "katex.min.css"), path.join(OUT_DIR, "vendor", "katex", "katex.min.css"));
  copyDir(path.join(katexDist, "fonts"), path.join(OUT_DIR, "vendor", "katex", "fonts"));

  const threeDir = path.join(__dirname, "node_modules", "three");
  const vendorThree = path.join(OUT_DIR, "vendor", "three");
  fs.mkdirSync(vendorThree, { recursive: true });
  fs.copyFileSync(path.join(threeDir, "build", "three.module.min.js"), path.join(vendorThree, "three.module.min.js"));
  fs.copyFileSync(path.join(threeDir, "build", "three.core.min.js"), path.join(vendorThree, "three.core.min.js"));
  fs.copyFileSync(path.join(threeDir, "examples", "jsm", "controls", "OrbitControls.js"), path.join(vendorThree, "OrbitControls.js"));

  console.log(`Built static site into ${OUT_DIR}`);
}

main();
