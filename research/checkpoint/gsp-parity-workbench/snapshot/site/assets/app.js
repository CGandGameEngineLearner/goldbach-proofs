/* Goldbach Parity Workbench — Zero-Build Interactive Dependency Atlas & Notes Viewer */
(function () {
  "use strict";

  const DATA = window.GSP_WORKBENCH_DATA;
  if (!DATA) {
    document.body.innerHTML =
      "<div style='padding:40px;font-family:sans-serif'><h2>Missing workbench_bundle.js</h2><p>Run <code>python3 scripts/build_workbench_bundle.py</code> to generate <code>site/data/workbench_bundle.js</code>.</p></div>";
    return;
  }

  const LEVEL_COLORS = {
    "EXACT-ALGEBRA": "#10b981",
    "UNCONDITIONAL": "#14b8a6",
    "CONDITIONAL-ON-RH/GRH": "#3b82f6",
    "EXPLORATORY-CANDIDATE": "#f97316",
    "AUDIT-PENDING": "#f59e0b",
    "FINITE-CHECK": "#06b6d4",
    "NO-GO": "#ef4444",
    "OPEN": "#a855f7",
  };

  const OBLIGATIONS = [
    { id: "hbGroupingSupport", num: 1, title: "J=4 Möbius HB 槽分组与外层 μ²(ab) 条件化 [v2.4.0 已构造 / 待外部复核]", detail: "精确采用式 (13.38) 系数 4,-6,4,-1（狭缝上 j=1 恒零），完成 j=2,3,4 贪心二进盒划分与 τ₆ 除数界，并以 μ²(ab)=μ²(a)μ²(b)1_{(b,a)=1} 条件化 Type-II 系数。" },
    { id: "poissonCompleteMasks", num: 2, title: "完整含掩码 2D 与三重 1D Poisson 公式 [OPEN]", detail: "恢复全部单位条件 (abn, hk)=1 与粗糙筛掩码下的局部特征和及带坏素数调整的 Weil 界。" },
    { id: "zeroFreqActualNormalization", num: 3, title: "条件化支撑下 1/φ(b) 归一化与零模界 [v2.4.0 已构造 / 待外部复核]", detail: "在 (a,b)=1 条件化支撑上精确得 φ(a)/φ(ab)=1/φ(b)；g=1 零模精确归零，g>1 耦合层受 N^{1773/1900+ε} 控制。" },
    { id: "modularInverseLegality", num: 4, title: "全称 CRT 模逆合法性与非零频 Weil 求和 [模逆已证 / Weil OPEN]", detail: "Prop. 8.1 在平方自由互素支撑上证明 (c,bᵢ')=1 与 (b₂',ab₁)=1 恒成立（消除非互素分支）；完整非零频三重 Poisson + Weil 求和仍开放。" },
    { id: "mobiusMainTermCoprime", num: 5, title: "移动模数 (h, aN)=1 线性主项无条件界 [v2.4.0 已构造 / 待外部复核]", detail: "Prop. 9.1 先对 k 求和并按 1/φ(b) 加权得进展误差 N^{1621/1900+ε}，余下 (h,aN)=1 扭转 Möbius 和由无条件 PNT 控至 O_B(NL^{-B})。" },
    { id: "smallDivisorShift", num: 6, title: "小除数 d ≤ N^{0.01} 全多边形耦合移位与尾项 [AUDIT-PENDING]", detail: "在真多边形 497/950 上纳入 N₂ → N₂/d 耦合最优化，并独立证明 d > N^{0.01} 尾项可控。" },
    { id: "dyadicMellinEndpointSums", num: 7, title: "二进盒、1D 解耦 O(ℓ₂) 与除数/端点总预算 [AUDIT-PENDING]", detail: "给出从单盒 Σ(M,H) 回加至完整 C_N⁽²⁾ 的一次性误差合并表。" },
    { id: "exponentLedgerReconciled", num: 8, title: "四组指数口径统一对齐至真多边形 [已对账]", detail: "全仓库统一采用真多边形最坏角 497/950 → 7329/7600 (0.964342) 与 Type-I 359/380。" },
    { id: "round7BridgeVerified", num: 9, title: "与 Round 7 粗糙低秩核心的逐掩码桥梁 [OPEN]", detail: "全支撑有符号和估计不能自动传递至 Z_B*-粗糙平方自由低秩受限子集，须独立证明掩码转移界。" },
  ];

  const claimById = new Map(DATA.claim_registry.claims.map((c) => [c.id, c]));

  // ---------------- Theme & Tabs ----------------
  const themeBtn = document.getElementById("btn-theme");
  const savedTheme = localStorage.getItem("gsp_theme") || "dark";
  document.documentElement.setAttribute("data-theme", savedTheme);
  themeBtn.addEventListener("click", () => {
    const cur = document.documentElement.getAttribute("data-theme");
    const next = cur === "dark" ? "light" : "dark";
    document.documentElement.setAttribute("data-theme", next);
    localStorage.setItem("gsp_theme", next);
  });

  function switchTab(tabName) {
    document.querySelectorAll(".tab").forEach((b) => b.classList.toggle("active", b.dataset.tab === tabName));
    document.querySelectorAll(".panel").forEach((p) => p.classList.toggle("active", p.id === "tab-" + tabName));
  }
  document.querySelectorAll(".tab").forEach((b) => b.addEventListener("click", () => switchTab(b.dataset.tab)));

  // ---------------- KaTeX Helper ----------------
  function renderMath(el) {
    if (typeof window.renderMathInElement === "function") {
      try {
        window.renderMathInElement(el, {
          delimiters: [
            { left: "$$", right: "$$", display: true },
            { left: "$", right: "$", display: false },
            { left: "\\[", right: "\\]", display: true },
            { left: "\\(", right: "\\)", display: false },
          ],
          throwOnError: false,
        });
      } catch (e) {
        console.warn("KaTeX render warning:", e);
      }
    }
  }

  // ---------------- Safe Markdown -> HTML Renderer ----------------
  function escapeHtml(s) {
    return s.replace(/&/g, "&amp;").replace(/</g, "&lt;").replace(/>/g, "&gt;");
  }

  function renderMarkdown(md) {
    const mathTokens = [];
    const codeTokens = [];

    // 1. Protect fenced code blocks first
    let text = md.replace(/```([a-zA-Z0-9_-]*)\n([\s\S]*?)```/g, (_, lang, code) => {
      const idx = codeTokens.length;
      codeTokens.push(`<pre><code class="lang-${escapeHtml(lang)}">${escapeHtml(code)}</code></pre>`);
      return `@@CODEBLOCK_${idx}@@`;
    });

    // 2. Protect display math $$...$$ (escape HTML entities so <, >, & inside LaTeX never break HTML parsing)
    text = text.replace(/\$\$([\s\S]*?)\$\$/g, (m) => {
      const idx = mathTokens.length;
      mathTokens.push(`<div class="math-block">${escapeHtml(m)}</div>`);
      return `@@MATH_${idx}@@`;
    });

    // 3. Protect inline math $...$ (avoid matching escaped \$)
    text = text.replace(/(^|[^\\])\$([^\n$]+?)\$/g, (m, pre, inner) => {
      const idx = mathTokens.length;
      mathTokens.push(`$${escapeHtml(inner)}$`);
      return `${pre}@@MATH_${idx}@@`;
    });

    function formatInline(line) {
      let out = escapeHtml(line);
      out = out.replace(/`([^`]+)`/g, "<code>$1</code>");
      out = out.replace(/\*\*([^*]+)\*\*/g, "<strong>$1</strong>");
      out = out.replace(/\*([^*]+)\*/g, "<em>$1</em>");
      out = out.replace(/\[([^\]]+)\]\(([^)]+)\)/g, (_, label, href) => {
        if (/^https?:\/\//.test(href)) {
          return `<a href="${href}" target="_blank" rel="noopener">${label}</a>`;
        }
        return `<a href="#" class="internal-doc-link" data-href="${href}">${label}</a>`;
      });
      return out;
    }

    const lines = text.split(/\r?\n/);
    const html = [];
    let i = 0;

    while (i < lines.length) {
      const line = lines[i];
      if (!line.trim()) { i++; continue; }

      if (/^@@CODEBLOCK_\d+@@$/.test(line.trim())) {
        html.push(line.trim());
        i++;
        continue;
      }
      if (/^@@MATH_\d+@@$/.test(line.trim())) {
        html.push(line.trim());
        i++;
        continue;
      }
      if (/^---+$/.test(line.trim())) {
        html.push("<hr />");
        i++;
        continue;
      }
      const hm = line.match(/^(#{1,4})\s+(.*)$/);
      if (hm) {
        const lvl = hm[1].length;
        html.push(`<h${lvl}>${formatInline(hm[2])}</h${lvl}>`);
        i++;
        continue;
      }
      if (line.trim().startsWith(">")) {
        const bq = [];
        while (i < lines.length && lines[i].trim().startsWith(">")) {
          bq.push(formatInline(lines[i].replace(/^\s*>\s?/, "")));
          i++;
        }
        html.push(`<blockquote>${bq.join("<br />")}</blockquote>`);
        continue;
      }
      // GFM Table
      if (line.includes("|") && i + 1 < lines.length && /^\s*\|?[\s:-]+\|[\s|:-]*$/.test(lines[i + 1])) {
        const parseRow = (r) => r.trim().replace(/^\|/, "").replace(/\|$/, "").split("|").map((c) => formatInline(c.trim()));
        const headers = parseRow(line);
        i += 2;
        const rows = [];
        while (i < lines.length && lines[i].includes("|") && lines[i].trim() !== "") {
          rows.push(parseRow(lines[i]));
          i++;
        }
        html.push(
          `<table><thead><tr>${headers.map((h) => `<th>${h}</th>`).join("")}</tr></thead><tbody>${rows
            .map((r) => `<tr>${r.map((c) => `<td>${c}</td>`).join("")}</tr>`)
            .join("")}</tbody></table>`
        );
        continue;
      }
      // Unordered list
      if (/^\s*[-*]\s+/.test(line)) {
        const items = [];
        while (i < lines.length && /^\s*[-*]\s+/.test(lines[i])) {
          items.push(`<li>${formatInline(lines[i].replace(/^\s*[-*]\s+/, ""))}</li>`);
          i++;
        }
        html.push(`<ul>${items.join("")}</ul>`);
        continue;
      }
      // Ordered list
      if (/^\s*\d+\.\s+/.test(line)) {
        const items = [];
        while (i < lines.length && /^\s*\d+\.\s+/.test(lines[i])) {
          items.push(`<li>${formatInline(lines[i].replace(/^\s*\d+\.\s+/, ""))}</li>`);
          i++;
        }
        html.push(`<ol>${items.join("")}</ol>`);
        continue;
      }
      // Paragraph
      const para = [];
      while (
        i < lines.length &&
        lines[i].trim() !== "" &&
        !/^(#{1,4}\s|>\s?|---+$|\s*[-*]\s+|\s*\d+\.\s+|@@CODEBLOCK_|@@MATH_)/.test(lines[i])
      ) {
        para.push(formatInline(lines[i]));
        i++;
      }
      html.push(`<p>${para.join(" ")}</p>`);
    }

    let result = html.join("\n");
    result = result.replace(/@@CODEBLOCK_(\d+)@@/g, (_, idx) => codeTokens[Number(idx)]);
    result = result.replace(/@@MATH_(\d+)@@/g, (_, idx) => mathTokens[Number(idx)]);
    return result;
  }

  // ---------------- TAB 1: DAG VISUALIZER ----------------
  const dagNodes = DATA.dependency_dag.nodes;
  const dagEdges = DATA.dependency_dag.edges;
  document.getElementById("pill-dag-stats").textContent = `${dagNodes.length} Nodes / ${dagEdges.length} Edges (Acyclic DAG)`;

  const parentsMap = new Map(dagNodes.map((n) => [n, []]));
  const childrenMap = new Map(dagNodes.map((n) => [n, []]));
  dagEdges.forEach((e) => {
    childrenMap.get(e.source).push(e);
    parentsMap.get(e.target).push(e);
  });

  const depthMap = new Map();
  function computeDepth(n) {
    if (depthMap.has(n)) return depthMap.get(n);
    const ps = parentsMap.get(n);
    const d = ps.length === 0 ? 0 : Math.max(...ps.map((e) => computeDepth(e.source) + 1));
    depthMap.set(n, d);
    return d;
  }
  dagNodes.forEach(computeDepth);

  const layers = new Map();
  dagNodes.forEach((n) => {
    const d = depthMap.get(n);
    if (!layers.has(d)) layers.set(d, []);
    layers.get(d).push(n);
  });

  const NODE_W = 192;
  const NODE_H = 58;
  const COL_GAP = 250;
  const ROW_GAP = 82;
  const posMap = new Map();
  const maxLayer = Math.max(...layers.keys());
  for (let col = 0; col <= maxLayer; col++) {
    const colNodes = layers.get(col) || [];
    colNodes.sort((a, b) => {
      const ka = (claimById.get(a)?.kind || "").startsWith("no") || a.includes("BAR") ? 1 : 0;
      const kb = (claimById.get(b)?.kind || "").startsWith("no") || b.includes("BAR") ? 1 : 0;
      return ka - kb || a.localeCompare(b);
    });
    colNodes.forEach((id, idx) => {
      posMap.set(id, { x: 40 + col * COL_GAP, y: 40 + idx * ROW_GAP });
    });
  }

  const svgEl = document.getElementById("dag-svg");
  const viewport = document.getElementById("dag-viewport");
  let viewState = { x: 16, y: 16, k: 0.72 };
  let selectedNodeId = null;

  function applyTransform() {
    viewport.setAttribute("transform", `translate(${viewState.x},${viewState.y}) scale(${viewState.k})`);
  }

  const SVG_NS = "http://www.w3.org/2000/svg";
  function svgNode(tag, attrs = {}) {
    const el = document.createElementNS(SVG_NS, tag);
    Object.entries(attrs).forEach(([k, v]) => el.setAttribute(k, String(v)));
    return el;
  }

  const edgeEls = [];
  const nodeEls = new Map();

  function buildDagSvg() {
    viewport.innerHTML = "";
    edgeEls.length = 0;
    nodeEls.clear();

    const edgeGroup = svgNode("g", { id: "edges-layer" });
    const nodeGroup = svgNode("g", { id: "nodes-layer" });
    viewport.appendChild(edgeGroup);
    viewport.appendChild(nodeGroup);

    dagEdges.forEach((e) => {
      const p1 = posMap.get(e.source);
      const p2 = posMap.get(e.target);
      const x1 = p1.x + NODE_W;
      const y1 = p1.y + NODE_H / 2;
      const x2 = p2.x;
      const y2 = p2.y + NODE_H / 2;
      const dx = Math.max(45, (x2 - x1) * 0.45);
      const d = `M ${x1} ${y1} C ${x1 + dx} ${y1}, ${x2 - dx} ${y2}, ${x2} ${y2}`;
      const path = svgNode("path", { d, class: "dag-edge", "marker-end": "url(#arrow-default)" });
      const title = svgNode("title");
      title.textContent = `${e.source} → ${e.target} (${e.relation}): ${e.label}`;
      path.appendChild(title);
      edgeGroup.appendChild(path);
      edgeEls.push({ edge: e, el: path });
    });

    dagNodes.forEach((id) => {
      const c = claimById.get(id);
      const p = posMap.get(id);
      const color = LEVEL_COLORS[c.evidence_level] || "#64748b";
      const g = svgNode("g", { class: "dag-node", transform: `translate(${p.x},${p.y})` });
      const rect = svgNode("rect", {
        width: NODE_W,
        height: NODE_H,
        fill: "var(--bg-elev)",
        stroke: color,
      });
      const bar = svgNode("rect", { width: 6, height: NODE_H, fill: color, rx: 3 });
      const tId = svgNode("text", { x: 14, y: 19, fill: color, "font-size": 10.5, "font-weight": 700 });
      tId.textContent = `${c.id} | ${c.evidence_level}`;
      const shortTitle = c.title.length > 26 ? c.title.slice(0, 25) + "…" : c.title;
      const tTitle = svgNode("text", { x: 14, y: 37, fill: "var(--text)", "font-size": 11.5, "font-weight": 600 });
      tTitle.textContent = shortTitle;
      const tRound = svgNode("text", { x: 14, y: 51, fill: "var(--text-muted)", "font-size": 9.8 });
      tRound.textContent = c.round;

      g.appendChild(rect);
      g.appendChild(bar);
      g.appendChild(tId);
      g.appendChild(tTitle);
      g.appendChild(tRound);
      g.addEventListener("click", (ev) => {
        ev.stopPropagation();
        selectDagNode(id);
      });
      nodeGroup.appendChild(g);
      nodeEls.set(id, g);
    });

    applyTransform();
  }

  function getAncestors(id) {
    const vis = new Set();
    const stack = [id];
    while (stack.length) {
      const cur = stack.pop();
      for (const e of parentsMap.get(cur) || []) {
        if (!vis.has(e.source)) { vis.add(e.source); stack.push(e.source); }
      }
    }
    return vis;
  }

  function getDescendants(id) {
    const vis = new Set();
    const stack = [id];
    while (stack.length) {
      const cur = stack.pop();
      for (const e of childrenMap.get(cur) || []) {
        if (!vis.has(e.target)) { vis.add(e.target); stack.push(e.target); }
      }
    }
    return vis;
  }

  function selectDagNode(id) {
    selectedNodeId = id;
    const anc = getAncestors(id);
    const desc = getDescendants(id);
    const activeSet = new Set([id, ...anc, ...desc]);

    nodeEls.forEach((el, nid) => {
      el.classList.toggle("selected", nid === id);
      el.classList.toggle("dimmed", !activeSet.has(nid));
    });

    edgeEls.forEach(({ edge, el }) => {
      const isUp = (edge.target === id || anc.has(edge.target)) && anc.has(edge.source);
      const isDown = (edge.source === id || desc.has(edge.source)) && desc.has(edge.target);
      el.classList.toggle("edge-up", isUp);
      el.classList.toggle("edge-down", isDown);
      el.classList.toggle("dimmed", !isUp && !isDown);
      el.setAttribute("marker-end", isUp ? "url(#arrow-up)" : isDown ? "url(#arrow-down)" : "url(#arrow-default)");
    });

    const c = claimById.get(id);
    const color = LEVEL_COLORS[c.evidence_level] || "#64748b";
    const directParents = parentsMap.get(id) || [];
    const directChildren = childrenMap.get(id) || [];
    const assumptionsText = c.assumptions.length ? c.assumptions.join(", ") : "无外部未证猜想 (Unconditional / Algebra)";

    const inspector = document.getElementById("dag-inspector");
    inspector.innerHTML = `
      <div class="inspector-meta">
        <span class="badge" style="color:${color};border-color:${color}">${c.evidence_level}</span>
        <span class="badge">${c.round}</span>
        <span class="badge">${c.kind}</span>
      </div>
      <h3>${c.id}: ${escapeHtml(c.title)}</h3>
      <p style="font-size:13px;color:var(--text-muted)">${escapeHtml(c.summary)}</p>
      <div style="font-size:12px;margin:10px 0">
        <strong>显式外部假设：</strong> <code>${escapeHtml(assumptionsText)}</code><br/>
        <strong>文档出处：</strong> <code>${escapeHtml(c.doc_ref)}</code>
      </div>
      <div style="font-size:12px;margin-top:12px">
        <strong style="color:#38bdf8">上游直接依赖 (${directParents.length}) / 全祖先 (${anc.size})</strong>
        <ul class="dep-list">
          ${directParents.length ? directParents.map((e) => `<li class="dep-item" data-jump="${e.source}"><span><strong>${e.source}</strong></span><span>${escapeHtml(e.label)}</span></li>`).join("") : "<li class='dep-item'>无上游前置节点（起点）</li>"}
        </ul>
        <strong style="color:#f59e0b">下游直接流向 (${directChildren.length}) / 全后代 (${desc.size})</strong>
        <ul class="dep-list">
          ${directChildren.length ? directChildren.map((e) => `<li class="dep-item" data-jump="${e.target}"><span><strong>${e.target}</strong></span><span>${escapeHtml(e.label)}</span></li>`).join("") : "<li class='dep-item'>终点节点</li>"}
        </ul>
      </div>
      <div class="inspector-actions">
        <button class="btn-primary" id="ins-open-doc">阅读对应文档章节</button>
      </div>
    `;

    inspector.querySelectorAll("[data-jump]").forEach((el) => {
      el.addEventListener("click", () => selectDagNode(el.dataset.jump));
    });
    document.getElementById("ins-open-doc").addEventListener("click", () => {
      openDocByPath(c.doc_ref);
      switchTab("reader");
    });
  }

  // Pan & Zoom
  let dragging = false, dragStart = { x: 0, y: 0 };
  svgEl.addEventListener("mousedown", (e) => {
    if (e.target.closest(".dag-node")) return;
    dragging = true;
    dragStart = { x: e.clientX - viewState.x, y: e.clientY - viewState.y };
  });
  window.addEventListener("mousemove", (e) => {
    if (!dragging) return;
    viewState.x = e.clientX - dragStart.x;
    viewState.y = e.clientY - dragStart.y;
    applyTransform();
  });
  window.addEventListener("mouseup", () => { dragging = false; });
  svgEl.addEventListener("wheel", (e) => {
    e.preventDefault();
    const factor = e.deltaY < 0 ? 1.1 : 0.91;
    viewState.k = Math.min(2.2, Math.max(0.32, viewState.k * factor));
    applyTransform();
  }, { passive: false });
  svgEl.addEventListener("click", () => {
    if (!selectedNodeId) return;
    selectedNodeId = null;
    applyDagFilters();
  });

  document.getElementById("dag-zoom-in").addEventListener("click", () => { viewState.k = Math.min(2.2, viewState.k * 1.18); applyTransform(); });
  document.getElementById("dag-zoom-out").addEventListener("click", () => { viewState.k = Math.max(0.32, viewState.k * 0.85); applyTransform(); });
  document.getElementById("dag-reset").addEventListener("click", () => { viewState = { x: 16, y: 16, k: 0.72 }; selectedNodeId = null; applyTransform(); applyDagFilters(); });

  // Filters
  const roundFilter = document.getElementById("dag-round-filter");
  const roundsUnique = [...new Set(DATA.claim_registry.claims.map((c) => c.round.split(" ")[0] + (c.round.startsWith("Round") ? " " + c.round.split(" ")[1] : "")))];
  roundsUnique.forEach((r) => {
    const opt = document.createElement("option");
    opt.value = r;
    opt.textContent = r;
    roundFilter.appendChild(opt);
  });

  const activeLevels = new Set(Object.keys(LEVEL_COLORS));
  const chipsWrap = document.getElementById("dag-level-chips");
  Object.keys(LEVEL_COLORS).forEach((lvl) => {
    const b = document.createElement("button");
    b.className = "chip active";
    b.textContent = lvl;
    b.style.borderLeft = `4px solid ${LEVEL_COLORS[lvl]}`;
    b.addEventListener("click", () => {
      if (activeLevels.has(lvl)) activeLevels.delete(lvl);
      else activeLevels.add(lvl);
      b.classList.toggle("active", activeLevels.has(lvl));
      applyDagFilters();
    });
    chipsWrap.appendChild(b);
  });

  const dagSearch = document.getElementById("dag-search");
  function applyDagFilters() {
    const q = dagSearch.value.trim().toLowerCase();
    const rf = roundFilter.value;
    const matchSet = new Set();
    dagNodes.forEach((id) => {
      const c = claimById.get(id);
      const lvlOk = activeLevels.has(c.evidence_level);
      const rOk = rf === "ALL" || c.round.startsWith(rf);
      const qOk = !q || `${c.id} ${c.title} ${c.summary} ${c.round}`.toLowerCase().includes(q);
      if (lvlOk && rOk && qOk) matchSet.add(id);
    });
    nodeEls.forEach((el, nid) => {
      el.classList.remove("selected");
      el.classList.toggle("dimmed", !matchSet.has(nid));
    });
    edgeEls.forEach(({ edge, el }) => {
      el.classList.remove("edge-up", "edge-down");
      el.setAttribute("marker-end", "url(#arrow-default)");
      el.classList.toggle("dimmed", !(matchSet.has(edge.source) && matchSet.has(edge.target)));
    });
  }
  dagSearch.addEventListener("input", applyDagFilters);
  roundFilter.addEventListener("change", applyDagFilters);
  buildDagSvg();

  // ---------------- TAB 2: RESEARCH NOTES & LEAN READER ----------------
  const docListEl = document.getElementById("doc-list");
  const leanListEl = document.getElementById("lean-list");
  let currentReaderItem = null;

  function renderReaderItem(item, isLean) {
    currentReaderItem = { ...item, isLean };
    document.querySelectorAll(".nav-list li").forEach((li) => li.classList.toggle("active", li.dataset.path === item.path));
    document.getElementById("reader-tag").textContent = isLean ? "Lean 4 Interface" : item.tag;
    document.getElementById("reader-title").textContent = item.title;
    document.getElementById("reader-path").textContent = item.path;
    const body = document.getElementById("reader-content");
    if (isLean) {
      body.innerHTML = `<pre><code class="lang-lean">${escapeHtml(item.content)}</code></pre>`;
    } else {
      body.innerHTML = renderMarkdown(item.content);
      renderMath(body);
      body.querySelectorAll(".internal-doc-link").forEach((a) => {
        a.addEventListener("click", (ev) => {
          ev.preventDefault();
          const href = a.dataset.href;
          const base = href.split("/").pop();
          const targetDoc = DATA.docs.find((d) => d.path.endsWith(base));
          const targetLean = DATA.lean_files.find((l) => l.path.endsWith(base));
          if (targetDoc) renderReaderItem(targetDoc, false);
          else if (targetLean) renderReaderItem(targetLean, true);
        });
      });
    }
    document.querySelector(".reader-main").scrollTop = 0;
  }

  function openDocByPath(relPath) {
    const found = DATA.docs.find((d) => d.path === relPath);
    if (found) renderReaderItem(found, false);
  }

  DATA.docs.forEach((doc) => {
    const li = document.createElement("li");
    li.dataset.path = doc.path;
    li.textContent = doc.title;
    li.addEventListener("click", () => renderReaderItem(doc, false));
    docListEl.appendChild(li);
  });
  DATA.lean_files.forEach((lf) => {
    const li = document.createElement("li");
    li.dataset.path = lf.path;
    li.textContent = lf.title;
    li.addEventListener("click", () => renderReaderItem(lf, true));
    leanListEl.appendChild(li);
  });

  document.getElementById("btn-copy-doc").addEventListener("click", () => {
    if (!currentReaderItem) return;
    navigator.clipboard?.writeText(currentReaderItem.content);
    document.getElementById("btn-copy-doc").textContent = "已复制 ✓";
    setTimeout(() => (document.getElementById("btn-copy-doc").textContent = "复制原文"), 1500);
  });

  renderReaderItem(DATA.docs[0], false);

  // ---------------- TAB 3: ROUND 8 THEOREM 2B TRUE POLYGON EXPLORER ----------------
  const sliderA0 = document.getElementById("slider-a0");
  const sliderD = document.getElementById("slider-dshift");
  const sliverSvg = document.getElementById("sliver-svg");

  function renderSliverExplorer() {
    const A0 = parseFloat(sliderA0.value);
    const dShift = parseFloat(sliderD.value);
    document.getElementById("val-a0").textContent = A0.toFixed(3);
    document.getElementById("val-dshift").textContent = dShift.toFixed(3);

    const tau = 77 / 76;
    const axMin = 0.49;
    const ax39 = 39 / 76;
    const axMaxTrue = tau - axMin; // 497/950

    const eIIOff = (m, h) => (11 / 8) * m + 0.5 * h;
    const eI = (m, h) => Math.max(A0 + 1.5 * h, m + 0.5 * h, A0 + 0.5 * h + (1 - m), 1 - 0.5 * h);
    const eDiag = (m, h) => 0.5 * (1 + m - A0 + h);

    const r1 = eIIOff(ax39, 0.5);
    const r2 = eIIOff(ax39, ax39);
    const r4Off = eIIOff(axMaxTrue, axMin);
    const r4TypeI = eI(axMin, axMaxTrue);
    const r4Diag = eDiag(axMaxTrue, axMin);
    const r4WithD = r4Off + dShift;
    const n2ACoupled = 1 - tau + A0;
    const n2AUncoupled = 1 - 2 * axMaxTrue + A0;

    const minC = 0.484, maxC = 0.532;
    const padL = 62, padR = 24, padT = 26, padB = 52;
    const W = 560, H = 440;
    const px = (v) => padL + ((v - minC) / (maxC - minC)) * (W - padL - padR);
    const py = (v) => H - padB - ((v - minC) / (maxC - minC)) * (H - padT - padB);

    let grid = "";
    [0.49, 0.50, 0.51, 0.52, 0.53].forEach((t) => {
      grid += `<line x1="${px(t)}" y1="${padT}" x2="${px(t)}" y2="${H - padB}" stroke="var(--border)" stroke-dasharray="3 3" />`;
      grid += `<line x1="${padL}" y1="${py(t)}" x2="${W - padR}" y2="${py(t)}" stroke="var(--border)" stroke-dasharray="3 3" />`;
      grid += `<text x="${px(t)}" y="${H - padB + 18}" text-anchor="middle" fill="var(--text-muted)" font-size="11">${t.toFixed(2)}</text>`;
      grid += `<text x="${padL - 8}" y="${py(t) + 4}" text-anchor="end" fill="var(--text-muted)" font-size="11">${t.toFixed(2)}</text>`;
    });

    const polyPts = `${px(axMin)},${py(axMin)} ${px(axMaxTrue)},${py(axMin)} ${px(axMin)},${py(axMaxTrue)}`;
    const scriptPts = `${px(0.5)},${py(0.5)} ${px(ax39)},${py(0.5)} ${px(0.5)},${py(ax39)}`;

    sliverSvg.innerHTML = `
      ${grid}
      <line x1="${padL}" y1="${H - padB}" x2="${W - padR}" y2="${H - padB}" stroke="var(--text-muted)" />
      <line x1="${padL}" y1="${padT}" x2="${padL}" y2="${H - padB}" stroke="var(--text-muted)" />
      <text x="${(padL + W - padR) / 2}" y="${H - 14}" text-anchor="middle" fill="var(--text)" font-size="12" font-weight="600">α_M = log_N M</text>
      <text x="18" y="${(padT + H - padB) / 2}" text-anchor="middle" transform="rotate(-90 18 ${(padT + H - padB) / 2})" fill="var(--text)" font-size="12" font-weight="600">α_H = log_N H</text>

      <rect x="${px(axMin)}" y="${py(ax39)}" width="${px(ax39) - px(axMin)}" height="${py(axMin) - py(ax39)}"
            fill="rgba(59,130,246,0.12)" stroke="#3b82f6" stroke-dasharray="5 4" stroke-width="1.6" />

      <polygon points="${polyPts}" fill="rgba(245,158,11,0.22)" stroke="#f59e0b" stroke-width="2.4" />
      <polygon points="${scriptPts}" fill="rgba(16,185,129,0.26)" stroke="#10b981" stroke-width="1.8" />

      <circle cx="${px(ax39)}" cy="${py(0.5)}" r="5" fill="#10b981" />
      <text x="${px(ax39) + 6}" y="${py(0.5) - 6}" fill="#34d399" font-size="10.5" font-weight="700">R1 (39/76, 1/2): ${r1.toFixed(6)}</text>

      <circle cx="${px(ax39)}" cy="${py(ax39)}" r="5" fill="#3b82f6" />
      <text x="${px(ax39) + 6}" y="${py(ax39) - 5}" fill="#60a5fa" font-size="10.5" font-weight="700">R2 (39/76, 39/76): ${r2.toFixed(6)}</text>

      <circle cx="${px(axMaxTrue)}" cy="${py(axMin)}" r="6.5" fill="#ef4444" stroke="#fff" stroke-width="1.5" />
      <text x="${px(axMaxTrue) - 8}" y="${py(axMin) - 12}" text-anchor="end" fill="#fca5a5" font-size="11" font-weight="800">真多边形最坏角 (497/950, 0.49): ${r4Off.toFixed(6)}</text>

      <circle cx="${px(axMin)}" cy="${py(axMaxTrue)}" r="5.5" fill="#f59e0b" stroke="#fff" stroke-width="1.3" />
      <text x="${px(axMin) + 8}" y="${py(axMaxTrue) + 4}" fill="#fcd34d" font-size="10.5" font-weight="700">Type-I 最坏角 (0.49, 497/950): ${r4TypeI.toFixed(6)}</text>
    `;

    const cls = (val) => (val < 0.97 ? "v-good" : val < 1.0 ? "v-warn" : "v-bad");
    document.getElementById("sliver-metrics").innerHTML = `
      <div class="metric-box"><div class="k">真多边形 Type-II 离对角</div><div class="v ${cls(r4Off)}">${r4Off.toFixed(6)}</div><div class="sub">精确 7329/7600 | 余量 ${(1 - r4Off).toFixed(6)}</div></div>
      <div class="metric-box"><div class="k">叠加小除数 +d 移位后</div><div class="v ${cls(r4WithD)}">${r4WithD.toFixed(6)}</div><div class="sub">保守加性惩罚 +${dShift.toFixed(3)} ${r4WithD < 1 ? "(< 1 仍有余量)" : "(≥ 1 失控!)"}</div></div>
      <div class="metric-box"><div class="k">真多边形 Type-I 最坏</div><div class="v ${cls(r4TypeI)}">${r4TypeI.toFixed(6)}</div><div class="sub">主导项 A₀ + (3/2)(497/950)</div></div>
      <div class="metric-box"><div class="k">Type-II 对角项最坏</div><div class="v ${cls(r4Diag)}">${r4Diag.toFixed(6)}</div><div class="sub">½(1 − A₀ + 77/76)</div></div>
      <div class="metric-box"><div class="k">耦合 N₂/A 裕量</div><div class="v ${n2ACoupled > 0 ? "v-good" : "v-bad"}">+${n2ACoupled.toFixed(6)}</div><div class="sub">非耦合下界 +${n2AUncoupled.toFixed(6)}</div></div>
      <div class="metric-box"><div class="k">口径 1 / 口径 2 对比</div><div class="v">${r1.toFixed(4)} / ${r2.toFixed(4)}</div><div class="sub">581/608 vs 585/608 (均低于真多边形)</div></div>
    `;
  }

  sliderA0.addEventListener("input", renderSliverExplorer);
  sliderD.addEventListener("input", renderSliverExplorer);
  document.getElementById("btn-reset-sliver").addEventListener("click", () => {
    sliderA0.value = "0.16";
    sliderD.value = "0.01";
    renderSliverExplorer();
  });
  renderSliverExplorer();

  // 9 Audit Obligations Checklist
  const savedOb = JSON.parse(localStorage.getItem("gsp_thm2b_ob") || "{}");
  const obWrap = document.getElementById("obligations-list");
  function renderObligations() {
    obWrap.innerHTML = "";
    let done = 0;
    OBLIGATIONS.forEach((ob) => {
      const isChecked = !!savedOb[ob.id];
      if (isChecked) done++;
      const div = document.createElement("label");
      div.className = "ob-item" + (isChecked ? " checked" : "");
      div.innerHTML = `
        <input type="checkbox" ${isChecked ? "checked" : ""} />
        <div>
          <div class="ob-title">#${ob.num} <code>${ob.id}</code> — ${ob.title}</div>
          <div class="ob-detail">${ob.detail}</div>
        </div>
      `;
      div.querySelector("input").addEventListener("change", (ev) => {
        savedOb[ob.id] = ev.target.checked;
        localStorage.setItem("gsp_thm2b_ob", JSON.stringify(savedOb));
        renderObligations();
      });
      obWrap.appendChild(div);
    });
    document.getElementById("obligations-progress").textContent = `${done} / ${OBLIGATIONS.length} 已本地复核`;
  }
  renderObligations();

  // ---------------- TAB 4: PARAMETERS & OPEN LEDGER ----------------
  const paramBody = document.querySelector("#param-table tbody");
  const paramSearch = document.getElementById("param-search");
  function renderParamTable() {
    const q = paramSearch.value.trim().toLowerCase();
    const rows = DATA.parameters.filter((p) => !q || Object.values(p).join(" ").toLowerCase().includes(q));
    paramBody.innerHTML = rows
      .map(
        (p) => `<tr>
          <td><strong>${escapeHtml(p.round)}</strong></td>
          <td><code>${escapeHtml(p.version)}</code></td>
          <td><code>${escapeHtml(p.parameter_name)}</code></td>
          <td><code>${escapeHtml(p.exact_value)}</code></td>
          <td>${escapeHtml(p.decimal_approx)}</td>
          <td><span class="badge" style="color:${LEVEL_COLORS[p.evidence_level] || "var(--accent)"}">${escapeHtml(p.evidence_level)}</span></td>
          <td>${escapeHtml(p.role_and_notes)}</td>
        </tr>`
      )
      .join("");
  }
  paramSearch.addEventListener("input", renderParamTable);
  renderParamTable();

  const openListEl = document.getElementById("open-items-list");
  openListEl.innerHTML = DATA.open_ledger.open_and_audit_items
    .map((it) => {
      const col = LEVEL_COLORS[it.status] || "#a855f7";
      return `<div class="open-item">
        <div>
          <span class="badge" style="color:${col};border-color:${col}">${it.status}</span>
          <span class="badge">${it.priority}</span>
          <code>${it.id}</code>
        </div>
        <h4>${escapeHtml(it.title)}</h4>
        <div style="color:var(--text-muted)">${escapeHtml(it.required_result)}</div>
      </div>`;
    })
    .join("");

  const fc = DATA.open_ledger.provenance_finite_checks;
  document.getElementById("finite-provenance").innerHTML = `
    <strong>历史有限核查溯源（FINITE-CHECK）：</strong>
    v5.24 = ${fc.v524_count.toLocaleString()} 项 | v5.37 = ${fc.v537_count.toLocaleString()} 项 | v5.50 = ${fc.v550_count.toLocaleString()} 项。<br/>
    <em>声明：${escapeHtml(fc.warning)}</em>
  `;

  window.addEventListener("load", () => {
    renderMath(document.body);
  });
})();
