/*
 * Shared front-end for all problem pages.
 *
 * A problem page sets <body data-problem="..."> and contains an empty
 * <section id="results">; this script builds the filters, the Delta panel and the
 * results table inside it. The landing page only uses the result counts.
 */
(function () {
  "use strict";

  const data = window.ATLAS_DATA || { papers: {}, results: [] };
  const A = window.Asymptotics;
  const PROBLEM = document.body.dataset.problem;

  // An LLL criterion is handled like a palette: its class is the key in the problem's COLOR_TREE, so results are
  // only compared within a class, and the classes form a hierarchy like palettes. The palette is not enumerable,
  // so the YAML shown or saved for a result keeps only `criterion`.
  for (const r of data.results) {
    if (r.criterion && !r.colors) {
      Object.defineProperty(r, "colors", { value: { latex: r.criterion.latex, expr: r.criterion.class }, enumerable: false });
    }
  }
  // Label of a result's palette: colors for colorings, the criterion for the LLL.
  const PALETTE_LABEL = PROBLEM === "lll" ? "Criterion" : "Colors";

  // ---------- vocabulary ----------

  const GRAPH_CLASSES = {
    general: "General graphs",
    "bounded-degree": "Constant-degree graphs",
    "growth-bounded": "Growth-bounded graphs",
    "bounded-arboricity": "Bounded-arboricity graphs",
    "girth-7": "Graphs of girth ≥ 7",
    bipartite: "Bipartite graphs",
    trees: "Trees",
    paths: "Paths",
    cycles: "Cycles",
  };
  // Each class's direct superclasses: a result for a superclass also holds for the class.
  const CLASS_PARENTS = {
    "bounded-degree": ["bounded-arboricity"], "growth-bounded": ["general"],
    "bounded-arboricity": ["general"], "girth-7": ["general"],
    bipartite: ["general"], trees: ["bipartite", "bounded-arboricity", "girth-7"],
    paths: ["trees"], cycles: ["bounded-arboricity"],
  };
  // Classes that fix the value of Delta (cycles and paths have Delta <= 2): results for them only make sense in these regimes.
  const CLASS_REGIMES = { "bounded-degree": ["const"], cycles: ["const"], paths: ["const"] };
  const ASSUMPTIONS = {
    "given-2-coloring": "Given a 2-coloring",
    "given-orientation-towards-root": "Given orientation towards root",
    "max-degree-log21": "Δ = ω(log²¹ n)",
    "min-degree-log7": "Min. degree Ω(log⁷ n)",
    "max-degree-log": "Δ = Ω(log n)",
    "max-degree-log1delta": "Δ = Ω(log^(1+δ) n)",
    "max-degree-constant": "Δ ≥ Δ₀ (large constant)",
    "max-degree-poly": "Δ = n^Ω(1)",
    "eps-greater-inverse-delta": "ε > 1/Δ",
    "max-degree-log-eps2": "Δ = Ω(ε⁻² log n)",
    "eps-greater-log-over-delta": "ε = Ω(log n / Δ)",
    "eps4-greater-log-delta-over-delta": "ε⁴ = Ω(log Δ / Δ)",
    "eps4-greater-log-delta-loglog2-over-delta": "ε⁴ = Ω(log Δ · log² log n / Δ)",
    "max-degree-loglog15": "d = O(log^(1/5) log n)",
    "variable-rank-2": "Each variable in ≤ 2 events",
    "variable-rank-3": "Each variable in ≤ 3 events",
    "min-degree-log-max-degree": "Min. degree ≥ C log(max. degree)",
  };
  // Assumptions shown in the Comments column rather than under the graph class. They still limit the regimes
  // of Delta a result applies in (ASSUMPTION_REGIMES).
  const ASSUMPTIONS_IN_COMMENTS = new Set(["max-degree-loglog15"]);
  const VARIANTS ={ directed: "Directed", undirected: "Undirected" };
  // Assumptions that bound Delta from below: results relying on them only apply in these regimes.
  const LARGE_DELTA = ["exp14", "exp13", "exp12", "exp23", "sqrtn", "n"];
  const ASSUMPTION_REGIMES = {
    "max-degree-log21": LARGE_DELTA, "min-degree-log7": LARGE_DELTA,
    "max-degree-log": ["log", "log2", "log3", ...LARGE_DELTA],
    "max-degree-log1delta": ["log2", "log3", ...LARGE_DELTA],
    "max-degree-poly": ["sqrtn", "n"],
    // With eps a constant, these need Delta = Omega(log n), resp. Delta = Omega(log^2 log n * log log log n).
    "max-degree-log-eps2": ["log", "log2", "log3", ...LARGE_DELTA],
    "eps-greater-log-over-delta": ["log", "log2", "log3", ...LARGE_DELTA],
    "eps4-greater-log-delta-loglog2-over-delta": ["exploglog", "sqrtlog", "log", "log2", "log3", ...LARGE_DELTA],
    // An upper bound on Delta (the dependency degree d of an LLL instance).
    "max-degree-loglog15": ["const", "logstar"],
  };

  // Lower bounds on the degree imply weaker ones: a result assuming the weaker bound also applies.
  const ALL_CLASSES = "__all";   // marks the "All" option of the graph class filter

  const ASSUMPTION_IMPLIES = {
    "max-degree-poly": ["max-degree-log21", "max-degree-log1delta", "max-degree-log", "max-degree-constant"],
    "max-degree-log21": ["max-degree-log1delta", "max-degree-log", "max-degree-constant"],
    "min-degree-log7": ["max-degree-log1delta", "max-degree-log", "max-degree-constant"],
    "max-degree-log1delta": ["max-degree-log", "max-degree-constant"],
    "max-degree-log": ["max-degree-constant"],
    // For eps < 1: Delta >= C log n / eps^2 implies eps >= C log n / Delta, which implies Delta >= C log n.
    "max-degree-log-eps2": ["eps-greater-log-over-delta", "max-degree-log", "max-degree-constant"],
    "eps-greater-log-over-delta": ["max-degree-log", "max-degree-constant"],
    "eps4-greater-log-delta-loglog2-over-delta": ["eps4-greater-log-delta-over-delta", "max-degree-constant"],
    "eps4-greater-log-delta-over-delta": ["max-degree-constant"],
    // LLL instances whose variables each affect at most 2 events also have rank at most 3.
    "variable-rank-2": ["variable-rank-3"],
  };
  const assumptionClosure = (list) => new Set((list || []).flatMap((a) => [a, ...(ASSUMPTION_IMPLIES[a] || [])]));

  // Problems where a lower bound proved for a smaller maximum degree also holds for every larger one: add a
  // disjoint star to raise the maximum degree. Not for colorings and degree splitting, whose palette or allowed
  // discrepancy grows with Delta, nor for sinkless orientation, where Delta is the minimum degree (a star's leaves
  // would be sinks), nor for the LLL, whose criterion gets stricter as d grows.
  const LOWER_BOUNDS_CARRY_UP = new Set(["maximal-matching", "mis", "network-decomposition"]);

  // A lower bound for a class with small Delta (e.g. Omega(log* n) on cycles) also holds for every larger Delta,
  // since graphs of maximum degree at most Delta include that class, as long as the bound does not depend on Delta
  // and the problem is one of LOWER_BOUNDS_CARRY_UP. Otherwise it only holds for the class's own Delta.
  const holdsForAllDelta = (r) => r.bound === "lower" && LOWER_BOUNDS_CARRY_UP.has(r.problem)
    && !/\bDelta\b/.test(r.runtime.expr);

  // Regimes of Delta a result applies in, or null for all of them.
  function allowedRegimes(r) {
    const limits = [holdsForAllDelta(r) ? null : CLASS_REGIMES[r.graph_class],
      ...(r.assumptions || []).map((a) => ASSUMPTION_REGIMES[a])]
      .filter(Boolean);
    if (!limits.length) return null;
    return limits.reduce((acc, ids) => acc.filter((id) => ids.includes(id)));
  }

  // Colorings with different numbers of colors are different problems; the key identifies the count.
  const colorsKey = (r) => (r.colors ? r.colors.expr.replace(/\s+/g, "") : null);
  // Likewise degree splittings with different discrepancies, and directed and undirected splitting.
  const discrepancyKey = (r) => (r.discrepancy ? r.discrepancy.expr.replace(/\s+/g, "") : null);
  const sameParameters = (s, r) => colorsKey(s) === colorsKey(r) && discrepancyKey(s) === discrepancyKey(r)
    && s.variant === r.variant;
  // Options of the Colors filter, per problem, as a hierarchy: an option shows the results of all options
  // below it (palettes of at most that size). `keys` are the exact color counts (colorsKey) placed at a
  // node; other counts fall back to their growth class (see colorGroup), or to "all" if the tree lacks it.
  const COLOR_TREES = {
    "vertex-coloring": {
      initial: { id: "delta1", exact: true },     // the Colors filter starts at exactly Delta + 1
      nodes: [
        { id: "all", parent: null, label: "All" },
        { id: "exp", parent: "all", latex: "\\exp(\\Delta)" },
        { id: "poly", parent: "exp", latex: "\\mathrm{poly}(\\Delta)" },
        { id: "linear", parent: "poly", latex: "\\text{linear in } \\Delta" },
        { id: "delta1", parent: "linear", latex: "\\Delta + 1", keys: ["Delta+1"] },
        // A chain below O(Delta): each palette option also lists the smaller palettes below it.
        { id: "delta", parent: "delta1", latex: "\\Delta", keys: ["Delta"] },
        { id: "const", parent: "delta", latex: "\\mathcal{O}(1)" },
      ],
    },
    "edge-coloring": {
      initial: { id: "two1", exact: true },       // the Colors filter starts at exactly 2Delta - 1
      fallback: { poly: "more", exp: "more" },   // growth classes of palettes not listed under `keys`
      nodes: [
        // (1+eps)Delta + O(sqrt(log n)) grows with n and fits no option below, so it is only under "All".
        { id: "all", parent: null, label: "All", keys: ["(1+eps)*Delta+O(sqrt(log(n)))"] },
        // Everything with more than 2Delta - 1 colors, as one option without an "exactly" mode.
        { id: "more", parent: "all", order: 0, latex: "> 2\\Delta - 1", single: true,
          keys: ["16.5*Delta", "50*Delta", "(2+eps)*Delta", "(8+eps)*Delta", "O(Delta^(1+eps))", "O(Delta*log(n))", "1.6*Delta+O(log(n)^(1+delta))"] },
        { id: "two1", parent: "all", order: 1, latex: "2\\Delta - 1", keys: ["2*Delta-1"] },
        { id: "two2", parent: "two1", latex: "2\\Delta - 2", keys: ["2*Delta-2"] },
        { id: "threehalveseps", parent: "two2", latex: "(3/2+\\varepsilon)\\Delta", keys: ["(3/2+eps)*Delta"] },
        { id: "threehalves", parent: "threehalveseps", latex: "3\\Delta/2", keys: ["3*Delta/2"] },
        { id: "eps", parent: "threehalves", latex: "(1+\\varepsilon)\\Delta", keys: ["(1+eps)*Delta"] },
        // Delta(1 + Delta^(-delta)) for any constant delta > 0, so it contains Delta + O(sqrt(Delta)) (delta < 1/2).
        { id: "sublinear", parent: "eps", latex: "\\Delta(1 + \\Delta^{-\\delta})", keys: ["Delta*(1+Delta^(-delta))"] },
        { id: "sqrt", parent: "sublinear", latex: "\\Delta + \\mathcal{O}(\\sqrt{\\Delta})",
          keys: ["Delta+O(sqrt(Delta))", "Delta+Otilde(sqrt(Delta))"] },
        { id: "o1", parent: "sqrt", latex: "\\Delta + \\mathcal{O}(1)", keys: ["Delta+2", "Delta+O(1)"] },
        { id: "delta1", parent: "o1", latex: "\\Delta + 1", keys: ["Delta+1"] },
        { id: "delta", parent: "delta1", latex: "\\Delta", keys: ["Delta"] },   // e.g. trees, bipartite graphs
        // Delta + O(log n) also contains the Delta + O(1) palettes (`includes`), besides its own.
        { id: "logn", parent: "all", order: 2, latex: "\\Delta + \\mathcal{O}(\\log n)", includes: ["o1"],
          keys: ["Delta+O(log(n))", "Delta+O(log(n)/log(log(n)))"] },
      ],
    },
    // LLL criteria, from the strongest assumption (any f, the root) to the weakest (ep(d+1) < 1). As with palettes,
    // an algorithm for a weaker criterion also solves instances meeting a stronger one, and a lower bound for a
    // stronger criterion also holds for a weaker one.
    lll: {
      nodes: [
        { id: "all", parent: null, label: "Any", latex: "\\text{any}", keys: ["any"] },
        { id: "exponential", parent: "all", latex: "\\text{exponential}", keys: ["exponential"] },
        { id: "polynomial", parent: "exponential", latex: "\\text{polynomial}", keys: ["polynomial"] },
        { id: "optimal", parent: "polynomial", latex: "ep(d+1) < 1", keys: ["optimal"] },
      ],
    },
  };
  const COLOR_TREE = (COLOR_TREES[PROBLEM] || COLOR_TREES["vertex-coloring"]).nodes;
  // LLL criterion classes, from the weakest assumption to the strongest: the colored stripe on the left of a
  // criterion cell (.crit-<id> in style.css) and its legend above the table.
  const CRITERION_CLASSES = [
    { id: "optimal", name: "Optimal", latex: "ep(d+1) < 1" },
    { id: "polynomial", name: "Polynomial", latex: "p \\cdot \\mathrm{poly}(d) < 1" },
    { id: "exponential", name: "Exponential", latex: "p < 2^{-\\Theta(d)}" },
    { id: "any", name: "Any", latex: "p \\cdot f(d) < 1" },
  ];
  const COLOR_NODE = Object.fromEntries(COLOR_TREE.map((n) => [n.id, n]));
  const RANDOMNESS_RANK = { deterministic: 0, randomized: 1 };
  const MODEL_RANK = { CONGEST: 0, LOCAL: 1 };   // a CONGEST algorithm also runs in LOCAL

  // ---------- palettes, graph classes and settings (problem pages and the LOCAL overview) ----------

  const colorTreeOf = (problem) => COLOR_TREES[problem] || COLOR_TREES["vertex-coloring"];
  const colorNodesOf = new Map();
  function colorNodeMap(problem) {
    if (!colorNodesOf.has(problem)) colorNodesOf.set(problem, Object.fromEntries(colorTreeOf(problem).nodes.map((n) => [n.id, n])));
    return colorNodesOf.get(problem);
  }

  // Growth class of a number of colors, read off at Delta = n.
  const colorGroups = new Map();
  function colorGroup(r) {
    if (!r.colors) return null;
    const key = colorsKey(r);
    if (!colorGroups.has(key)) {
      const atN = A.REGIMES.find((g) => g.id === "n");
      const s = A.simplify(r.colors.expr, atN);
      let id;
      if (s.error) id = "exp";                                // only exponentials in Delta fail here
      else if (s.term.v.every((x) => Math.abs(x) < 1e-9)) id = "const";
      else if (A.compare(s.term, A.simplify("Delta", atN).term) <= 0) id = "linear";
      else id = "poly";
      colorGroups.set(key, id);
    }
    return colorGroups.get(key);
  }

  // The most specific color tree node of a result: an exact-count leaf if one matches, else its growth class.
  function colorNodeOf(problem, r) {
    if (!r.colors) return null;
    const tree = colorTreeOf(problem);
    const exact = tree.nodes.find((n) => (n.keys || []).includes(colorsKey(r)));
    if (exact) return exact.id;
    const group = colorGroup(r);
    if ((tree.fallback || {})[group]) return tree.fallback[group];
    return colorNodeMap(problem)[group] ? group : "all";
  }

  // Does the colors option `id` include result r (r's node is `id` or below it)?
  function inColorOptionOf(problem, r, id) {
    if (id === null || id === "all") return true;
    const nodes = colorTreeOf(problem).nodes;
    const byId = colorNodeMap(problem);
    // Walk up the tree from r's node; an option with `includes` also contains those nodes' subtrees.
    const seen = new Set();
    const stack = [colorNodeOf(problem, r)];
    while (stack.length) {
      const n = stack.pop();
      if (!n || seen.has(n)) continue;
      if (n === id) return true;
      seen.add(n);
      stack.push(byId[n].parent);
      for (const m of nodes) if ((m.includes || []).includes(n)) stack.push(m.id);
    }
    return false;
  }

  function classAndAncestors(c) {
    const out = new Set([c]);
    const stack = [c];
    while (stack.length) for (const p of CLASS_PARENTS[stack.pop()] || []) if (!out.has(p)) { out.add(p); stack.push(p); }
    return out;
  }

  // Does result s also hold in the setting of result r? An algorithm carries over to stronger models
  // (CONGEST -> LOCAL), to randomized algorithms and to subclasses; a lower bound the other way round:
  // to weaker models (LOCAL -> CONGEST), to deterministic algorithms and to superclasses.
  function appliesTo(s, r) {
    if (s.problem !== r.problem || s.bound !== r.bound || !sameParameters(s, r)) return false;
    const [from, to] = r.bound === "lower" ? [r, s] : [s, r];
    return RANDOMNESS_RANK[from.randomness] <= RANDOMNESS_RANK[to.randomness]
      && MODEL_RANK[from.model] <= MODEL_RANK[to.model]
      && classAndAncestors(to.graph_class).has(from.graph_class)
      && (from.assumptions || []).every((a) => assumptionClosure(to.assumptions).has(a));
  }

  // Classes that fix the maximum degree, for comparing a lower bound's palette with a chosen one.
  const FIXED_DELTA = { cycles: 2, paths: 2 };
  // The value of a palette expression such as "Delta+1", "3" or "(1+eps)*Delta" for a given Delta, or null.
  // Constants of a result (eps etc.) are small, as in the asymptotic engine.
  const SMALL = { eps: 0.1, delta: 0.1, gamma: 0.1 };
  function paletteValue(expr, delta) {
    const ev = (node) => {
      if (node.type === "num") return node.value;
      if (node.type === "var") return node.name === "Delta" ? delta : SMALL[node.name] ?? null;
      if (node.type !== "bin") return null;
      const a = ev(node.l), b = ev(node.r);
      if (a === null || b === null) return null;
      return { "+": a + b, "-": a - b, "*": a * b, "/": a / b, "^": a ** b }[node.op];
    };
    try { return ev(A.parse(expr)); } catch (e) { return null; }
  }

  // Does result s count for the palette (a color tree node with an exact count)? An algorithm with at most that
  // many colors also solves it; a lower bound holds for every palette up to its own (compared at the fixed degree
  // of its class, e.g. 3 colors on cycles is a (Delta + 1)-coloring there).
  function paletteFitsOf(problem, s, palette) {
    if (!palette) return true;
    if (s.bound === "upper") return inColorOptionOf(problem, s, palette.id);
    const delta = FIXED_DELTA[s.graph_class];
    if (delta !== undefined && !s.criterion) {   // LLL criteria are classes, not color counts
      const mine = paletteValue(s.colors.expr, delta), wanted = paletteValue(palette.keys[0], delta);
      return mine !== null && wanted !== null && wanted <= mine;
    }
    return inColorOptionOf(problem, { id: `palette-${palette.id}`, colors: { expr: palette.keys[0] } }, colorNodeOf(problem, s));
  }

  // ---------- DOM helpers ----------

  function el(tag, attrs, children) {
    const node = document.createElement(tag);
    for (const [k, v] of Object.entries(attrs || {})) {
      if (v === undefined || v === null) continue;
      if (k === "class") node.className = v;
      else if (k === "text") node.textContent = v;
      else node.setAttribute(k, v);
    }
    for (const c of children || []) node.append(c);
    return node;
  }

  function tex(latex, cls) {
    const span = el("span", { class: cls });
    if (window.katex) window.katex.render(latex, span, { throwOnError: false });
    else span.textContent = latex;
    return span;
  }

  // Roughly how many characters a formula takes when rendered (commands like \log count as their text).
  // A formula split into lines with \\ (e.g. in an aligned environment) counts its longest line.
  function visibleLength(latex) {
    const lines = latex.replace(/\\(begin|end)\{\w+\}|&/g, "").split("\\\\");
    if (lines.length > 1) return Math.max(...lines.map(visibleLength));
    return latex
      .replace(/\\(left|right|bigl|bigr|mathcal|mathrm|widetilde|text|operatorname|displaystyle)\b/g, "")
      .replace(/\\(log|max|min|poly|exp)\b/g, (m) => m.slice(1))
      .replace(/\\[a-zA-Z]+/g, "x")
      .replace(/\\[,;!: ]/g, "")
      .replace(/[{}\s^_]/g, "").length;
  }

  // A runtime formula, set smaller when it is long, so the runtime column stays narrow.
  function runtimeTex(latex) {
    const n = visibleLength(latex);
    return tex(latex, n > 44 ? "runtime runtime-xlong" : n > 30 ? "runtime runtime-long" : "runtime");
  }

  function humanize(slug) {
    const s = slug.replace(/-/g, " ");
    return s.charAt(0).toUpperCase() + s.slice(1);
  }

  function renderMath(root) {
    if (root && window.renderMathInElement) {
      window.renderMathInElement(root, { delimiters: [{ left: "$", right: "$", display: false }], throwOnError: false });
    }
  }

  // ---------- shared page parts ----------

  const PROBLEMS = {
    "maximal-matching": { name: "Maximal matching", page: "maximal-matching.html" },
    mis: { name: "MIS", page: "mis.html" },
    "vertex-coloring": { name: "Vertex coloring", page: "vertex-coloring.html" },
    "edge-coloring": { name: "Edge coloring", page: "edge-coloring.html" },
    "network-decomposition": { name: "Network decomposition", page: "network-decomposition.html" },
    "degree-splitting": { name: "Degree splitting", page: "degree-splitting.html" },
    "sinkless-orientation": { name: "Sinkless orientation", page: "sinkless-orientation.html" },
    lll: { name: "Lovász Local Lemma", page: "lll.html" },
  };
  const problemInfo = (id) => PROBLEMS[id] || { name: humanize(id), page: null };
  // Per-problem table options. bestColumn: false drops the "State of the art for" column (the badge stays).
  // epsTiebreak: algorithms that tie for every Delta (e.g. since eps counts as a constant) are compared by
  // their dependence on eps, so that O(eps^-1 log n) beats O(eps^-1 log(1/eps) log n).
  // degree: the parameter the Delta slider sets (runtimes still write it Delta), as a symbol, its LaTeX and a name.
  const TABLE_OPTIONS = {
    "degree-splitting": { bestColumn: false, epsTiebreak: true,
      footer: "Algorithms that tie for every Δ are compared by their dependence on ε." },
    // LLL runtimes depend on the criterion as well as on n and d, so the results are not ranked at all.
    lll: { ranking: false, unrankedFooter: "Results are not ranked as state of the art: their runtimes depend on the criterion as well as on n and d.", degree: { symbol: "d", latex: "d", name: "Dependency degree", long: "dependency degree" } },
  };
  const tableOptions = {
    bestColumn: true, ranking: true, epsTiebreak: false, footer: "",
    degree: { symbol: "Δ", latex: "\\Delta", name: "Max. degree", long: "maximum degree" },
    ...(TABLE_OPTIONS[PROBLEM] || {}),
  };
  if (!tableOptions.ranking) tableOptions.bestColumn = false;   // no state of the art, so no ranges of it either
  const DEG = tableOptions.degree;

  function problemLink(id, text) {
    const p = problemInfo(id);
    return p.page ? el("a", { href: p.page, text: text || p.name }) : el("span", { text: text || p.name });
  }

  // A model chip, linking to the model's page (local.html, congest.html).
  function modelChip(model) {
    return el("a", { class: "chip model", href: `${model.toLowerCase()}.html`, title: `The ${model} model`, text: model });
  }

  function modelChips(models) {
    return models.map(modelChip);
  }

  // The randomness chip: a small die for randomized results (the full word is in the tooltip), none for
  // deterministic ones.
  function randomnessChips(randomness) {
    if (randomness !== "randomized") return [];
    const pips = [[5, 5], [11, 5], [8, 8], [5, 11], [11, 11]]
      .map(([cx, cy]) => svg("circle", { cx, cy, r: 1.3, fill: "currentColor" }));
    const die = svg("svg", { class: "dice", viewBox: "0 0 16 16", width: "1.15em", height: "1.15em", "aria-hidden": "true" }, [
      svg("rect", { x: 1.5, y: 1.5, width: 13, height: 13, rx: 3, fill: "none", stroke: "currentColor", "stroke-width": 1.4 }),
      ...pips,
    ]);
    return [el("span", { class: "chip randomized dice-chip", title: "Randomized", role: "img", "aria-label": "Randomized" }, [die])];
  }

  // Table cell listing the papers of a result or reduction; no sources means folklore.
  // A comment as nodes; "[[result-id]]" becomes a link to that result on its problem page, labelled with
  // its paper, like the result a reduction is applied to ("[[paper-id]]" links a paper as in the Source column).
  function commentNodes(text) {
    return text.split(/(\[\[[a-z0-9-]+\]\])/).filter(Boolean).map((part) => {
      const ref = part.match(/^\[\[([a-z0-9-]+)\]\]$/);
      if (!ref) return document.createTextNode(part);
      const result = data.results.find((x) => x.id === ref[1]);
      if (result) {
        const label = (result.sources && sourceLabel(result.sources[0])) || result.title;
        const page = problemInfo(result.problem).page;
        return page ? el("a", { href: `${page}#${result.id}`, title: result.title, text: label })
          : el("span", { title: result.title, text: label });
      }
      const paper = data.papers[ref[1]];
      if (!paper) return document.createTextNode(part);
      const tooltip = `${paper.title}\n${paper.authors.join(", ")}`;
      return paper.public_url
        ? el("a", { href: paper.public_url, title: tooltip, target: "_blank", rel: "noopener", text: paper.label })
        : el("span", { title: tooltip, text: paper.label });
    });
  }

  // Short label of a source: the paper's label ("GG, 2024"), or the name of a source that is not a paper.
  function sourceLabel(s) {
    if (s.name) return s.name;
    const paper = data.papers[s.paper];
    return paper ? paper.label : s.paper;
  }

  function sourceCell(sources) {
    const cell = el("td", { class: "col-source" });
    if (!sources || !sources.length) {
      cell.append(el("span", { class: "folklore", text: "Folklore" }));
      return cell;
    }
    sources.forEach((s, i) => {
      const paper = data.papers[s.paper];
      const block = el("div");
      if (s.name) {
        // A document that is not a paper (not in the bibliography): its name links to it.
        block.append(el("a", { href: s.url, title: s.url, target: "_blank", rel: "noopener", text: s.name }));
        const ai = s.ai_generated ? el("span", { class: "chip ai-generated", text: "AI-generated",
          title: "Generated by AI and not peer-reviewed; the claims may be wrong" }) : null;
        if (ai || s.reference) {
          const sub = el("span", { class: "sub" });
          if (ai) sub.append(ai);
          if (s.reference) sub.append(s.reference);
          block.append(sub);
        }
      } else if (!paper) {
        block.append(el("span", { class: "label", text: s.paper }));
      } else {
        const tooltip = `${paper.title}\n${paper.authors.join(", ")}`;
        block.append(paper.public_url
          ? el("a", { href: paper.public_url, title: tooltip, target: "_blank", rel: "noopener", text: paper.label })
          : el("span", { class: "label", title: tooltip, text: paper.label }));
        const venues = paper.versions.filter((v) => v.type !== "preprint").map((v) => `${v.venue} ${v.year}`).join(" · ");
        // The reference ("Theorem 1.3") links to the theorem itself when the source has a url.
        const reference = !s.reference ? null
          : s.url ? el("a", { class: "theorem-link", href: s.url, target: "_blank", rel: "noopener",
                              title: "Open this theorem in the paper", text: s.reference })
            : document.createTextNode(s.reference);
        const parts = [venues ? document.createTextNode(venues) : null, reference].filter(Boolean);
        // A paper with only preprint versions (arXiv or a manuscript) has not been peer-reviewed yet.
        const preprint = paper.versions.every((v) => v.type === "preprint")
          ? el("span", { class: "chip preprint", title: "Not yet peer-reviewed", text: "Preprint" }) : null;
        if (parts.length || preprint) {
          const sub = el("span", { class: "sub" });
          if (preprint) sub.append(preprint);
          parts.forEach((p, i) => { if (i) sub.append(" · "); sub.append(p); });
          block.append(sub);
        }
      }
      if (i > 0) block.style.marginTop = "6px";
      cell.append(block);
    });
    return cell;
  }

  const FOOTER_DECOMPOSITION = `
    Only algorithms for general graphs are marked. One is state of the art if no other result matching the filters is at least as good in
    runtime, number of colors and cluster diameter at the same time, and better in one of them. A strong-diameter
    decomposition counts as at least as good as a weak-diameter one with the same parameters, a deterministic result
    also counts for randomized algorithms, and a CONGEST result also counts for LOCAL.
    Parameters such as λ are treated as fixed constants when comparing.
    Results obtained by a reduction from another problem say so in the Comments column (see Reductions).`;

  const FOOTER = `
    “State of the art for” compares the results at sample values of Δ (from constant through log* n, polylogarithmic and
    quasi-polylogarithmic to polynomial), so the ranges shown are approximate.
    A result that ties for the best somewhere is still not state of the art if another result is at least as fast
    for every Δ and faster for some Δ (e.g. O(Δ²) + log* n next to O(√Δ) + log* n).
    Only the results that match the current filters are compared, so the state of the art is the best among them.
    Only algorithms for general graphs are marked; algorithms for smaller graph classes are listed but not ranked.
    The randomness filter lists only algorithms of that kind. A CONGEST result also counts for LOCAL, and a result
    without an assumption also counts where the assumption holds.
    For colorings, only results with the same number of colors are compared, for degree splitting only
    results for the same variant and discrepancy, and for the Lovász Local Lemma only results for the same class
    of criteria.
    Results obtained by a reduction from another problem say so in the Comments column (see Reductions).`;

  const FOOTER_LOWER = `
    “State of the art for” compares the lower bounds at sample values of Δ (from constant through log* n, polylogarithmic and
    quasi-polylogarithmic to polynomial), so the ranges shown are approximate.
    A lower bound is marked as state of the art if no other lower bound matching the filters is stronger, neither
    for some Δ alone nor for every Δ at once (at least as strong everywhere and stronger somewhere).
    A lower bound counts in every setting it applies to, which is the reverse of algorithms: a lower bound for randomized
    algorithms also holds for deterministic ones, a LOCAL lower bound also holds in CONGEST, and a lower bound for a
    graph class also holds for its superclasses (e.g. trees for general graphs). The randomness and model filters list
    every lower bound that holds in the chosen setting; the graph class filter lists the bounds stated for that class.
    With all classes shown, the lower bounds are compared as bounds for general graphs, so a bound for cycles competes
    with one for trees. A bound for cycles, paths or bounded-degree graphs that does not involve Δ (such as
    Ω(log* n)) holds for every Δ for maximal matching, MIS and network decomposition, and only for constant Δ
    for the other problems.`;

  const RESULTS_TEMPLATE = `
    <div class="results-head">
      <h2 id="results-title" class="visually-hidden">Results</h2>
      <div class="bound-tabs" role="tablist" aria-labelledby="results-title">
        <button type="button" role="tab" data-bound="upper" aria-selected="true">Algorithms <span class="pill-count"></span></button>
        <button type="button" role="tab" data-bound="lower" aria-selected="false">Lower bounds <span class="pill-count"></span></button>
        <button type="button" role="tab" id="evolution-tab" aria-controls="evolution" aria-selected="false" hidden>Timeline</button>
      </div>
      <p class="count" id="result-count" aria-live="polite"></p>
    </div>

    <div id="tables-view" role="tabpanel">
    <div class="filter-bar" id="filter-bar">
      <div class="filter-item" id="randomness-group" data-options>
        <button type="button" class="filter-toggle" aria-expanded="false" aria-controls="fp-randomness">
          <span class="filter-label">Randomness</span>
          <span class="filter-value" id="fv-randomness"></span>
          <span class="chevron" aria-hidden="true"></span>
        </button>
        <div class="filter-popover" id="fp-randomness" role="group" aria-label="Randomness" hidden>
          <div class="segmented" data-key="randomness">
            <button type="button" data-value="deterministic" aria-pressed="true">Deterministic</button>
            <button type="button" data-value="randomized" aria-pressed="false">Randomized</button>
          </div>
        </div>
      </div>
      <div class="filter-item" id="model-group" data-options>
        <button type="button" class="filter-toggle" aria-expanded="false" aria-controls="fp-model">
          <span class="filter-label">Model</span>
          <span class="filter-value" id="fv-model"></span>
          <span class="chevron" aria-hidden="true"></span>
        </button>
        <div class="filter-popover" id="fp-model" role="group" aria-label="Model" hidden>
          <div class="segmented" data-key="model">
            <button type="button" data-value="LOCAL" aria-pressed="true">LOCAL</button>
            <button type="button" data-value="CONGEST" aria-pressed="false">CONGEST</button>
          </div>
        </div>
      </div>
      <div class="filter-item" id="variant-group" data-options hidden>
        <button type="button" class="filter-toggle" aria-expanded="false" aria-controls="fp-variant">
          <span class="filter-label">Variant</span>
          <span class="filter-value" id="fv-variant"></span>
          <span class="chevron" aria-hidden="true"></span>
        </button>
        <div class="filter-popover" id="fp-variant" role="group" aria-label="Variant" hidden>
          <div class="segmented" data-key="variant">
            <button type="button" data-value="directed" aria-pressed="true">Directed</button>
            <button type="button" data-value="undirected" aria-pressed="false">Undirected</button>
          </div>
        </div>
      </div>
      <div class="filter-item" id="diameter-group" data-options hidden>
        <button type="button" class="filter-toggle" aria-expanded="false" aria-controls="fp-diameter">
          <span class="filter-label">Diameter</span>
          <span class="filter-value" id="fv-diameter"></span>
          <span class="chevron" aria-hidden="true"></span>
        </button>
        <div class="filter-popover" id="fp-diameter" role="group" aria-label="Diameter" hidden>
          <div class="segmented" data-key="diameter">
            <button type="button" data-value="all" aria-pressed="true">All</button>
            <button type="button" data-value="strong" aria-pressed="false">Strong</button>
          </div>
        </div>
      </div>
      <div class="filter-item is-wide" id="colors-group" data-options hidden>
        <button type="button" class="filter-toggle" aria-expanded="false" aria-controls="fp-colors">
          <span class="filter-label">${PALETTE_LABEL}</span>
          <span class="filter-value" id="fv-colors"></span>
          <span class="chevron" aria-hidden="true"></span>
        </button>
        <div class="filter-popover" id="fp-colors" role="group" aria-label="${PALETTE_LABEL}" hidden>
          <div class="pills" id="colors-filter"></div>
        </div>
      </div>
      <div class="filter-item is-wide" id="classes-group" data-options>
        <button type="button" class="filter-toggle" aria-expanded="false" aria-controls="fp-classes">
          <span class="filter-label">Graph classes</span>
          <span class="filter-value" id="fv-classes"></span>
          <span class="chevron" aria-hidden="true"></span>
        </button>
        <div class="filter-popover" id="fp-classes" role="group" aria-label="Graph classes" hidden>
          <div class="pills" id="class-filter"></div>
        </div>
      </div>
      <div class="filter-item is-wide" id="years-group" hidden>
        <button type="button" class="filter-toggle" aria-expanded="false" aria-controls="fp-years">
          <span class="filter-label">Years</span>
          <span class="filter-value" id="timeline-value" aria-live="polite"></span>
          <span class="chevron" aria-hidden="true"></span>
        </button>
        <div class="filter-popover" id="fp-years" role="group" aria-label="Years" hidden>
          <div id="timelines"></div>
        </div>
      </div>
      <div class="filter-item is-wide" id="regime-panel">
        <button type="button" class="filter-toggle" aria-expanded="false" aria-controls="fp-regime">
          <span class="filter-label">${DEG.name} <span class="filter-symbol">${DEG.symbol}</span></span>
          <span class="filter-value" id="regime-value"></span>
          <span class="chevron" aria-hidden="true"></span>
        </button>
        <div class="filter-popover" id="fp-regime" role="group" aria-label="${DEG.name} ${DEG.symbol}" hidden>
          <input type="range" id="regime-slider" min="0" max="5" step="1" value="0"
                 aria-describedby="regime-note" aria-label="Asymptotic value of the ${DEG.long}">
          <div class="regime-ticks" id="regime-ticks"></div>
        </div>
      </div>
      <label class="only-best">
        <input type="checkbox" id="only-best"> Only state of the art
      </label>
    </div>
    <p class="regime-note" id="regime-note"></p>
    <p class="crit-legend" id="crit-legend" hidden></p>

    <div class="table-scroll">
      <table class="results-table">
        <thead>
          <tr>
            <th scope="col" class="col-year"><button type="button" class="sort" id="sort-year" aria-label="Sort by year">Year <span aria-hidden="true" id="sort-arrow">↓</span></button></th>
            <th scope="col"><button type="button" class="sort" id="sort-runtime">Runtime</button></th>
            <th scope="col" id="best-col">State of the art for</th>
            <th scope="col">Model</th>
            <th scope="col">Graph class</th>
            <th scope="col">Source</th>
            <th scope="col">Comments</th>
            <th scope="col" class="col-edit"><span class="visually-hidden">Edit or report</span></th>
          </tr>
        </thead>
        <tbody id="results-body"></tbody>
      </table>
    </div>
    <p class="empty" id="results-empty" hidden>No results match these filters.</p>
    <div class="missing-report entry-report">
      <button type="button" class="missing-btn" id="missing-btn" aria-expanded="false">
        <span class="missing-plus" aria-hidden="true"></span><span id="missing-label">Report missing algorithm</span>
      </button>
      <div class="missing-slot" id="missing-slot"></div>
    </div>
    </div>
    <div class="evolution" id="evolution" role="tabpanel" aria-labelledby="evolution-tab" hidden></div>`;

  // ---------- edit forms (papers in the bibliography, results in the tables) ----------
  // Every entry gets two buttons, and only one of them is shown. With scripts/serve.py running, /api/status
  // answers and <html data-editable> shows "Edit", whose form saves to data/. On the public site (GitHub Pages,
  // no server) the request fails and "Report an issue" is shown instead; it opens a prefilled GitHub issue.

  const REPO = "florian-schager/atlas";
  let editable = false;
  fetch("api/status").then((r) => (r.ok ? r.json() : null)).then((s) => {
    editable = !!(s && s.editable);
    document.documentElement.toggleAttribute("data-editable", editable);
  }).catch(() => {});

  function yamlScalar(v) {
    if (typeof v === "number" || typeof v === "boolean") return String(v);
    const s = String(v);
    const plain = /^[A-Za-z(Δ\\][^:#{}[\],&*!|>'"%@`]*$/.test(s) && !/\s$/.test(s)
      && !/^(true|false|null|yes|no|on|off)$/i.test(s);
    return plain ? s : JSON.stringify(s);
  }

  // YAML for an entry: nested objects and lists of objects, in the order of the keys given.
  function toYaml(value, indent = "") {
    const lines = [];
    for (const [k, v] of Object.entries(value)) {
      if (Array.isArray(v)) {
        lines.push(`${indent}${k}:`);
        for (const item of v) {
          if (item && typeof item === "object") {
            const inner = toYaml(item, `${indent}  `).split("\n").filter(Boolean);
            lines.push(`${indent}- ${inner[0].trimStart()}`, ...inner.slice(1));
          } else {
            lines.push(`${indent}- ${yamlScalar(item)}`);
          }
        }
      } else if (v && typeof v === "object") {
        lines.push(`${indent}${k}:`, toYaml(v, `${indent}  `).replace(/\n$/, ""));
      } else {
        lines.push(`${indent}${k}: ${yamlScalar(v)}`);
      }
    }
    return lines.join("\n") + "\n";
  }

  const options = (pairs, selected) => pairs.map(([value, text]) =>
    el("option", { value, selected: value === selected ? "" : null, text }));

  function field(label, input) {
    return el("label", { class: "bib-field" }, [el("span", { text: label }), input]);
  }

  function removeButton(row) {
    const b = el("button", { type: "button", class: "bib-remove", title: "Remove", "aria-label": "Remove", text: "×" });
    b.addEventListener("click", () => row.remove());
    return b;
  }

  // Save an entry through serve.py (then reload at `hash`), or show its YAML when saving is not available.
  async function saveEntry(kind, id, entry, status, yamlBox, hash) {
    if (!editable) {
      yamlBox.textContent = toYaml(entry);
      yamlBox.hidden = false;
      status.textContent = `Saving needs scripts/serve.py. Copy this into data/${kind}/${id}.yaml:`;
      return;
    }
    status.textContent = "Saving…";
    try {
      const res = await fetch(`api/${kind}/${id}`, {
        method: "POST", headers: { "Content-Type": "application/json" }, body: JSON.stringify(entry),
      });
      const reply = await res.json();
      if (!res.ok) { status.textContent = `Not saved: ${(reply.errors || ["unknown error"]).join("; ")}`; return; }
      status.textContent = `Saved to ${reply.saved}. Reloading…`;
      if (hash) location.hash = hash;
      location.reload();
    } catch (err) {
      status.textContent = `Not saved: ${err.message}`;
    }
  }

  // For a result obtained by a reduction, in the Comments column: "Reduction: [technique] applied to [result]",
  // e.g. "Reduction: Shattering applied to GG, 2024", or "Reduction: Line graph applied to MIS (GG, 2024)" when
  // the result is for another problem. The first chip links to the reduction on the Reductions page, the second
  // to the result.
  function reductionChips(r) {
    if (!r.reduce_to) return null;
    const prefix = el("span", { class: "reduction-word", text: "Reduction:" });
    const target = data.results.find((x) => x.id === r.reduce_to);
    if (!target) return el("span", { class: "reduction-chips" }, [prefix, el("span", { class: "chip via", text: r.reduce_to })]);
    const p = problemInfo(target.problem);
    const used = reductionFor(r, target);
    const sameProblem = target.problem === r.problem;
    // An algorithm comes from a reduction *to* the target's problem, a lower bound from a reduction *from* it.
    const name = target.colors && /^\d+$/.test(target.colors.latex) ? `${target.colors.latex}-coloring` : p.name;
    const text = used ? used.title : sameProblem ? "Reduction" : `to ${name}`;
    const title = sameProblem ? `Obtained from another ${p.name} result${used ? ` by ${used.title.toLowerCase()}` : ""}`
      : `Obtained by a reduction ${r.bound === "lower" ? "from" : "to"} ${name}${used ? ` (${used.title.toLowerCase()})` : ""}`;
    const via = used
      ? el("a", { class: "chip via", href: `reductions.html#${used.id}`, title, text })
      : el("span", { class: "chip via", title, text });

    const source = target.sources && sourceLabel(target.sources[0]);
    const label = source || target.title;
    const resultText = sameProblem ? label : `${name} (${label})`;
    const resultTitle = `Applied to: ${sameProblem ? "" : `${name}: `}${target.title}${source ? ` (${source})` : ""}`;
    const result = p.page
      ? el("a", { class: "chip result", href: `${p.page}#${target.id}`, title: resultTitle, text: resultText })
      : el("span", { class: "chip result", title: resultTitle, text: resultText });
    return el("span", { class: "reduction-chips" }, [
      el("span", { class: "reduction-target" }, [prefix, via]),
      // "applied to" stays with the result chip, so a wrapped line reads "applied to GG, 2024".
      el("span", { class: "reduction-target" }, [el("span", { class: "reduction-word", text: "applied to" }), result]),
    ]);
  }

  // The reduction that turns result `target` into result r (see data/reductions/): for an algorithm one from
  // r's problem to the target's, for a lower bound one from the target's problem to r's.
  function reductionFor(r, target) {
    if (r.via) return (data.reductions || []).find((x) => x.id === r.via);
    const [src, dst] = r.bound === "lower" ? [target.problem, r.problem] : [r.problem, target.problem];
    return (data.reductions || []).find((x) => x.from.problem === src && x.to.problem === dst
      && x.models.includes(r.model) && (!x.graph_class || x.graph_class === r.graph_class));
  }

  // Results that a result of `problem` can be derived from (see data/reductions/): algorithms for problems
  // it reduces to, or lower bounds for problems that reduce to it.
  function reductionTargets(problem, bound) {
    const lower = bound === "lower";
    const to = new Set((data.reductions || []).filter((x) => (lower ? x.to : x.from).problem === problem)
      .map((x) => (lower ? x.from : x.to).problem));
    return data.results.filter((x) => to.has(x.problem) && x.bound === bound)
      .map((x) => [x.id, `${problemInfo(x.problem).name}: ${x.title} (${sourceLabel(x.sources[0])})`])
      .sort((a, b) => a[1].localeCompare(b[1]));
  }

  // The Sources part of an edit form (results and reductions): one row per source, a paper or a document that is
  // not a paper (a name and a link to it, maybe AI-generated). value() reads the rows back as source objects.
  function sourcesEditor(list) {
    const input = (value, attrs) => el("input", { value: value ?? "", ...attrs });
    const paperChoices = Object.values(data.papers).map((p) => [p.id, `${p.label} — ${p.title}`])
      .sort((a, b) => a[1].localeCompare(b[1]));
    const sourceRow = (s) => {
      const row = el("div", { class: "bib-row source-row" });
      const other = s.paper === undefined;
      row.append(other
          ? input(s.name, { "data-k": "name", placeholder: "Name, e.g. DA-Slop", "aria-label": "Name" })
          : el("select", { "data-k": "paper", "aria-label": "Paper" }, options(paperChoices, s.paper)),
        input(s.reference, { "data-k": "reference", placeholder: "Reference, e.g. Theorem 1.3", "aria-label": "Reference" }),
        input(s.url, { "data-k": "url", placeholder: other ? "Link to the document" : "Link to the theorem",
                       "aria-label": "Link", type: "url" }),
        ...(other ? [el("label", {}, [el("input", { type: "checkbox", "data-flag": "ai_generated",
                                                    checked: s.ai_generated ? "" : null }), "AI-generated"])] : []),
        removeButton(row));
      return row;
    };
    const rows = el("div", { class: "bib-rows" }, (list || []).map(sourceRow));
    const addSource = el("button", { type: "button", class: "bib-add", text: "+ Source" });
    addSource.addEventListener("click", () => rows.append(sourceRow({ paper: paperChoices[0][0] })));
    const addOther = el("button", { type: "button", class: "bib-add", text: "+ Other source" });
    addOther.addEventListener("click", () => rows.append(sourceRow({})));
    return {
      fieldset: el("fieldset", {}, [el("legend", { text: "Sources" }), rows, addSource, addOther]),
      value: () => [...rows.querySelectorAll(".source-row")].map((row) => {
        const s = {};
        for (const inp of row.querySelectorAll("[data-k]")) if (inp.value.trim()) s[inp.dataset.k] = inp.value.trim();
        for (const box of row.querySelectorAll("[data-flag]")) if (box.checked) s[box.dataset.flag] = true;
        return s;
      }),
    };
  }

  // Open (or close) the edit form for result r in a table row below its row `tr`.
  function toggleResultForm(r, tr, btn) {
    const next = tr.nextElementSibling;
    if (next && next.classList.contains("edit-row")) {
      next.remove();
      btn.setAttribute("aria-expanded", "false");
      return;
    }
    btn.setAttribute("aria-expanded", "true");
    const close = () => { editRow.remove(); btn.setAttribute("aria-expanded", "false"); };

    const input = (value, attrs) => el("input", { value: value ?? "", ...attrs });
    const select = (pairs, selected, attrs) => el("select", attrs || {}, options(pairs, selected));
    const exprPair = (label, x) => {
      const latex = input(x && x.latex, { "aria-label": `${label} (LaTeX)`, placeholder: "LaTeX" });
      const expr = input(x && x.expr, { "aria-label": `${label} (expression)`, placeholder: "Expression, e.g. O(log(n))" });
      return { latex, expr, node: field(label, el("div", { class: "bib-row expr-pair" }, [latex, expr])) };
    };

    const title = input(r.title, { "aria-label": "Title" });
    const reduceTo = select([["", "— (solves the problem directly)"], ...reductionTargets(r.problem, r.bound)], r.reduce_to || "",
                            { "aria-label": "Reduction to" });
    const runtime = exprPair("Runtime", r.runtime);
    const preview = el("div", { class: "runtime-preview" });
    const showPreview = () => preview.replaceChildren(tex(runtime.latex.value || " "));
    runtime.latex.addEventListener("input", showPreview);
    showPreview();

    const isColoring = r.problem === "vertex-coloring" || r.problem === "edge-coloring";
    const colors = isColoring ? exprPair("Colors", r.colors) : null;
    const dec = r.decomposition || null;
    const decColors = r.problem === "network-decomposition" ? exprPair("Colors", dec && dec.colors) : null;
    const decDiameter = r.problem === "network-decomposition" ? exprPair("Diameter", dec && dec.diameter) : null;
    const decType = r.problem === "network-decomposition"
      ? select([["weak", "Weak"], ["strong", "Strong"]], dec && dec.diameter_type, { "aria-label": "Diameter type" }) : null;
    const isSplitting = r.problem === "degree-splitting";
    const discrepancy = isSplitting ? exprPair("Discrepancy", r.discrepancy) : null;
    const variant = isSplitting ? select(Object.entries(VARIANTS), r.variant, { "aria-label": "Variant" }) : null;
    const isLll = r.problem === "lll";
    const criterionClass = isLll ? select(COLOR_TREES.lll.nodes.map((n) => [n.keys[0], humanize(n.keys[0])]),
      r.criterion && r.criterion.class, { "aria-label": "Criterion class" }) : null;
    const criterionLatex = isLll ? input(r.criterion && r.criterion.latex,
      { "aria-label": "Criterion (LaTeX)", placeholder: "LaTeX, e.g. p(ed)^{32} < 1" }) : null;

    const bound = select([["upper", "Upper bound"], ["lower", "Lower bound"]], r.bound);
    const model = select([["LOCAL", "LOCAL"], ["CONGEST", "CONGEST"]], r.model);
    const randomness = select([["deterministic", "Deterministic"], ["randomized", "Randomized"]], r.randomness);
    const graphClass = select(Object.entries(GRAPH_CLASSES), r.graph_class);
    const year = input(r.year, { type: "number", min: "1900", max: "2100", class: "bib-year" });
    const status = select([["approved", "Approved"], ["pending", "Pending"], ["rejected", "Rejected"]], r.status);

    const assumptions = el("div", { class: "checks assumption-checks" }, Object.entries(ASSUMPTIONS).map(([id, text]) =>
      el("label", {}, [el("input", { type: "checkbox", value: id, checked: (r.assumptions || []).includes(id) ? "" : null }), text])));

    const sources = sourcesEditor(r.sources);
    const comments = input(r.comments, { maxlength: "80", "aria-label": "Comments" });

    const statusLine = el("p", { class: "bib-status", "aria-live": "polite" });
    const yamlBox = el("pre", { class: "bib-yaml", hidden: "" });
    const save = el("button", { type: "submit", class: "bib-save", text: editable ? "Save" : "Show YAML" });
    const cancel = el("button", { type: "button", class: "bib-cancel", text: "Cancel" });
    cancel.addEventListener("click", close);

    const parameterFields = [
      colors && colors.node, decColors && decColors.node, decDiameter && decDiameter.node,
      decType && field("Diameter type", decType),
      variant && field("Variant", variant), discrepancy && discrepancy.node,
      isLll && field("Criterion", el("div", { class: "bib-row expr-pair" }, [criterionClass, criterionLatex])),
    ].filter(Boolean);
    const form = el("form", { class: "bib-form result-form" }, [
      field("Title", title),
      field("Reduction to", reduceTo),
      runtime.node, preview,
      ...parameterFields,
      el("div", { class: "bib-row result-selects" }, [
        field("Bound", bound), field("Model", model), field("Randomness", randomness),
        field("Graph class", graphClass), field("Year", year), field("Status", status),
      ]),
      el("fieldset", {}, [el("legend", { text: "Assumptions" }), assumptions]),
      sources.fieldset,
      field("Comments (short, no full sentence)", comments),
      el("div", { class: "bib-actions" }, [save, cancel, statusLine]),
      yamlBox,
    ]);

    form.addEventListener("submit", async (e) => {
      e.preventDefault();
      const pair = (p) => ({ latex: p.latex.value.trim(), expr: p.expr.value.trim() });
      // Check the expressions with the site's own parser before saving, so the pages keep working.
      const exprs = [["Runtime", runtime], ["Colors", colors], ["Colors", decColors], ["Diameter", decDiameter],
                     ["Discrepancy", discrepancy]]
        .filter(([, p]) => p);
      for (const [label, p] of exprs) {
        try { A.parse(p.expr.value.trim()); } catch (err) {
          statusLine.textContent = `Not saved: ${label} expression: ${err.message}`;
          return;
        }
      }
      const out = { id: r.id, title: title.value.trim(), problem: r.problem };
      if (reduceTo.value) out.reduce_to = reduceTo.value;
      if (decColors) {
        out.decomposition = { colors: pair(decColors), diameter: pair(decDiameter), diameter_type: decType.value };
      }
      if (colors) out.colors = pair(colors);
      if (variant) out.variant = variant.value;
      if (discrepancy) out.discrepancy = pair(discrepancy);
      if (isLll) out.criterion = { class: criterionClass.value, latex: criterionLatex.value.trim() };
      Object.assign(out, { bound: bound.value, model: model.value, randomness: randomness.value,
                           graph_class: graphClass.value });
      const chosen = [...assumptions.querySelectorAll("input:checked")].map((c) => c.value);
      if (chosen.length) out.assumptions = chosen;
      out.runtime = pair(runtime);
      out.year = Number(year.value);
      out.sources = sources.value();
      if (comments.value.trim()) out.comments = comments.value.trim();
      out.status = status.value;
      await saveEntry("results", r.id, out, statusLine, yamlBox, r.id);
    });

    const editRow = el("tr", { class: "edit-row" }, [el("td", { colspan: String(tr.children.length) }, [form])]);
    tr.after(editRow);
    title.focus();
  }

  // Open (or close) the edit form for reduction r (data/reductions/) in a table row below its row `tr`.
  function toggleReductionForm(r, tr, btn) {
    const next = tr.nextElementSibling;
    if (next && next.classList.contains("edit-row")) {
      next.remove();
      btn.setAttribute("aria-expanded", "false");
      return;
    }
    btn.setAttribute("aria-expanded", "true");
    const close = () => { editRow.remove(); btn.setAttribute("aria-expanded", "false"); };

    const input = (value, attrs) => el("input", { value: value ?? "", ...attrs });
    const select = (pairs, selected, attrs) => el("select", attrs || {}, options(pairs, selected));
    const exprPair = (label, x, example) => {
      const latex = input(x && x.latex, { "aria-label": `${label} (LaTeX)`, placeholder: "LaTeX" });
      const expr = input(x && x.expr, { "aria-label": `${label} (expression)`, placeholder: `Expression, e.g. ${example}` });
      return { label, latex, expr, node: field(label, el("div", { class: "bib-row expr-pair" }, [latex, expr])) };
    };
    const pair = (p) => ({ latex: p.latex.value.trim(), expr: p.expr.value.trim() });

    // A side of the reduction (from / to): the problem, with its number of colors for colorings and its
    // criterion for the LLL. The parameter fields follow the chosen problem; values typed in stay when switching.
    const problemChoices = Object.entries(PROBLEMS).map(([id, p]) => [id, p.name]);
    const side = (label, s) => {
      const problem = select(problemChoices, s.problem, { "aria-label": `${label}: problem` });
      const colors = exprPair(`${label}: colors`, s.colors, "Delta + 1");
      const critClass = select(COLOR_TREES.lll.nodes.map((n) => [n.keys[0], humanize(n.keys[0])]),
        s.criterion && s.criterion.class, { "aria-label": `${label}: criterion class` });
      const critLatex = input(s.criterion && s.criterion.latex,
        { "aria-label": `${label}: criterion (LaTeX)`, placeholder: "LaTeX, e.g. p(ed)^{32} < 1" });
      const crit = field(`${label}: criterion`, el("div", { class: "bib-row expr-pair" }, [critClass, critLatex]));
      const params = el("div", { class: "reduction-side-params" });
      const isColoring = () => ["vertex-coloring", "edge-coloring"].includes(problem.value);
      const show = () => params.replaceChildren(...(isColoring() ? [colors.node] : []),
                                                ...(problem.value === "lll" ? [crit] : []));
      problem.addEventListener("change", show);
      show();
      return {
        node: el("div", { class: "reduction-side" }, [field(label, problem), params]),
        exprs: () => (isColoring() ? [colors] : []),
        value: () => ({
          problem: problem.value,
          ...(isColoring() && (colors.latex.value.trim() || colors.expr.value.trim()) ? { colors: pair(colors) } : {}),
          ...(problem.value === "lll" ? { criterion: { class: critClass.value, latex: critLatex.value.trim() } } : {}),
        }),
      };
    };
    const from = side("From", r.from);
    const to = side("To", r.to);

    const title = input(r.title, { "aria-label": "Title" });
    const runtime = exprPair("Runtime", r.runtime, "T + O(C * D)");
    const preview = el("div", { class: "runtime-preview" });
    const showPreview = () => preview.replaceChildren(tex(runtime.latex.value || " "));
    runtime.latex.addEventListener("input", showPreview);
    showPreview();

    const graph = select(Object.entries(INSTANCE_GRAPHS).map(([id, g]) => [id, g.name]), r.instance.graph,
                         { "aria-label": "Instance graph" });
    const instN = exprPair("Instance: n'", r.instance.n, "n");
    const instDelta = exprPair("Instance: Δ'", r.instance.Delta, "Delta^2");

    const models = el("div", { class: "checks" }, ["LOCAL", "CONGEST"].map((m) =>
      el("label", {}, [el("input", { type: "checkbox", value: m, checked: r.models.includes(m) ? "" : null }), m])));
    const randomness = select([["", "Deterministic"], ["randomized", "Randomized (the reduction uses randomness)"]],
                              r.randomness || "");
    const graphClass = select([["", "All graphs"], ...Object.entries(GRAPH_CLASSES)], r.graph_class || "");
    const year = input(r.year, { type: "number", min: "1900", max: "2100", class: "bib-year", placeholder: "Folklore" });
    const status = select([["approved", "Approved"], ["pending", "Pending"], ["rejected", "Rejected"]], r.status);
    const assumptions = el("div", { class: "checks assumption-checks" }, Object.entries(ASSUMPTIONS).map(([id, text]) =>
      el("label", {}, [el("input", { type: "checkbox", value: id, checked: (r.assumptions || []).includes(id) ? "" : null }), text])));
    const sources = sourcesEditor(r.sources);
    const comments = input(r.comments, { maxlength: "80", "aria-label": "Comments" });

    const statusLine = el("p", { class: "bib-status", "aria-live": "polite" });
    const yamlBox = el("pre", { class: "bib-yaml", hidden: "" });
    const save = el("button", { type: "submit", class: "bib-save", text: editable ? "Save" : "Show YAML" });
    const cancel = el("button", { type: "button", class: "bib-cancel", text: "Cancel" });
    cancel.addEventListener("click", close);

    const form = el("form", { class: "bib-form result-form reduction-form" }, [
      field("Technique", title),
      el("div", { class: "bib-row reduction-sides" }, [from.node, to.node]),
      runtime.node, preview,
      el("div", { class: "bib-row result-selects" }, [field("Instance graph", graph)]),
      instN.node, instDelta.node,
      el("div", { class: "bib-row result-selects" }, [
        field("Randomness", randomness), field("Graph class", graphClass), field("Year", year), field("Status", status),
      ]),
      el("fieldset", {}, [el("legend", { text: "Models" }), models]),
      el("fieldset", {}, [el("legend", { text: "Assumptions (carried by the algorithms derived through it)" }), assumptions]),
      sources.fieldset,
      field("Comments (short, no full sentence)", comments),
      el("div", { class: "bib-actions" }, [save, cancel, statusLine]),
      yamlBox,
    ]);

    form.addEventListener("submit", async (e) => {
      e.preventDefault();
      // Check the expressions with the site's own parser before saving, so the pages keep working.
      for (const p of [runtime, instN, instDelta, ...from.exprs(), ...to.exprs()]) {
        try { A.parse(p.expr.value.trim()); } catch (err) {
          statusLine.textContent = `Not saved: ${p.label} expression: ${err.message}`;
          return;
        }
      }
      const chosenModels = [...models.querySelectorAll("input:checked")].map((c) => c.value);
      if (!chosenModels.length) { statusLine.textContent = "Not saved: choose at least one model."; return; }
      const out = { id: r.id, title: title.value.trim(), from: from.value(), to: to.value() };
      if (randomness.value) out.randomness = randomness.value;
      out.instance = { graph: graph.value, n: pair(instN), Delta: pair(instDelta) };
      if (graphClass.value) out.graph_class = graphClass.value;
      const chosen = [...assumptions.querySelectorAll("input:checked")].map((c) => c.value);
      if (chosen.length) out.assumptions = chosen;
      out.runtime = pair(runtime);
      out.models = chosenModels;
      if (year.value.trim()) out.year = Number(year.value);
      const list = sources.value();
      if (list.length) out.sources = list;
      if (comments.value.trim()) out.comments = comments.value.trim();
      out.status = status.value;
      await saveEntry("reductions", r.id, out, statusLine, yamlBox, r.id);
    });

    const editRow = el("tr", { class: "edit-row" }, [el("td", { colspan: String(tr.children.length) }, [form])]);
    tr.after(editRow);
    title.focus();
  }

  // ---------- reporting an issue (public site) ----------

  const REPORT_TOPICS = [
    { short: "Runtime", label: "Issue with runtime",
      hint: "e.g. the runtime, model, randomness or graph class is stated wrongly" },
    { short: "Citation", label: "Issue with citation",
      hint: "e.g. wrong paper, theorem number, authors, venue or link" },
    { short: "Correctness", label: "Issue with correctness",
      hint: "e.g. the result is wrong, superseded, or needs an assumption that is missing" },
    { short: "Other", label: "Other issue", hint: "Anything else" },
  ];
  const MAX_URL = 8000;   // GitHub rejects much longer links to its new-issue page

  // Link to a new issue in the atlas repository: the first of the bodies (longest first) whose link GitHub
  // accepts, or null if none does.
  function newIssueUrl(title, ...bodies) {
    for (const body of bodies) {
      const url = `https://github.com/${REPO}/issues/new?title=${encodeURIComponent(title)}&body=${encodeURIComponent(body)}`;
      if (url.length <= MAX_URL) return url;
    }
    return null;
  }

  // Open the issue link in a new tab, with a fallback link in `status` in case the tab is blocked.
  function openIssue(url, status) {
    if (!url) { status.textContent = "The text is too long for a GitHub link. Please shorten it."; return; }
    window.open(url, "_blank", "noopener");
    status.replaceChildren("GitHub opens in a new tab. If it does not, ",
      el("a", { href: url, target: "_blank", rel: "noopener", text: "open the issue here" }), ".");
  }

  const REPORT_NOTE = "This opens a new issue on GitHub, filled in with what you entered here. You can still edit it "
    + "there; nothing is sent until you submit it on GitHub (which needs a GitHub account).";

  // Link to a new issue about an entry, with the reporter's notes and the entry's data.
  // `info`: { kind ("results" or "papers"), id, kindName, title, details: [markdown lines], yaml }.
  function issueUrl(info, chosen) {
    const title = `[${chosen.map((t) => t.topic.short).join(", ")}] ${info.title}`;
    const file = `data/${info.kind}/${info.id}.yaml`;
    const head = [
      `**${info.kindName}:** \`${info.id}\` — ${info.title}`,
      ...info.details,
      `**On the atlas:** ${location.origin}${location.pathname}#${info.id}`,
      `**Data file:** https://github.com/${REPO}/blob/main/${file}`,
    ].join("  \n");
    const body = (yaml) => [
      head,
      ...chosen.map((t) => `### ${t.topic.label}\n\n${t.text}`),
      yaml ? `<details>\n<summary>Current entry (${file})</summary>\n\n\`\`\`yaml\n${yaml}\`\`\`\n\n</details>`
        : "_The current entry is too long to include here; see the data file above._",
    ].join("\n\n");
    return newIssueUrl(title, body(info.yaml), body(null));
  }

  // The report form: one checkbox per topic (several can be chosen), each with its own text field.
  function reportForm(info, close) {
    const topics = REPORT_TOPICS.map((topic) => {
      const box = el("input", { type: "checkbox", value: topic.short.toLowerCase() });
      const text = el("textarea", { rows: "3", placeholder: topic.hint, "aria-label": `${topic.label}: details`, hidden: "" });
      box.addEventListener("change", () => {
        text.hidden = !box.checked;
        if (box.checked) text.focus();
      });
      return { topic, box, text, node: el("div", { class: "report-topic" }, [el("label", {}, [box, topic.label]), text]) };
    });
    const status = el("p", { class: "bib-status", "aria-live": "polite" });
    const submit = el("button", { type: "submit", class: "bib-save", text: "Open GitHub issue ↗" });
    const cancel = el("button", { type: "button", class: "bib-cancel", text: "Cancel" });
    cancel.addEventListener("click", close);

    const form = el("form", { class: "bib-form report-form" }, [
      el("fieldset", {}, [el("legend", { text: `What is wrong with ${info.what}? Select all that apply.` }),
        ...topics.map((t) => t.node)]),
      el("p", { class: "report-note", text: REPORT_NOTE }),
      el("div", { class: "bib-actions" }, [submit, cancel, status]),
    ]);

    form.addEventListener("submit", (e) => {
      e.preventDefault();
      const chosen = topics.filter((t) => t.box.checked);
      if (!chosen.length) { status.textContent = "Select at least one option."; topics[0].box.focus(); return; }
      const empty = chosen.find((t) => !t.text.value.trim());
      if (empty) { status.textContent = `Describe the ${empty.topic.label.toLowerCase()} in its text field.`; empty.text.focus(); return; }
      openIssue(issueUrl(info, chosen.map((t) => ({ topic: t.topic, text: t.text.value.trim() }))), status);
    });
    return { form, focus: () => topics[0].box.focus() };
  }

  // The form behind "Report missing algorithm / lower bound": a link to the paper (required), and optionally
  // the reference in the paper, the runtime, the model and comments.
  function missingForm(problem, bound, close) {
    const noun = bound === "lower" ? "lower bound" : "algorithm";
    const name = problemInfo(problem).name;
    const link = el("input", { type: "url", required: "", placeholder: "https://arxiv.org/abs/… or https://doi.org/…" });
    const reference = el("input", { placeholder: "e.g. Theorem 1.3" });
    const runtime = el("input", { placeholder: bound === "lower" ? "e.g. Ω(log* n)" : "e.g. O(log Δ + log* n)" });
    const model = el("select", {}, options([["", "Not specified"], ["LOCAL", "LOCAL"], ["CONGEST", "CONGEST"],
                                            ["other", "Other (see comments)"]], ""));
    const comments = el("textarea", { rows: "3",
      placeholder: "e.g. randomized, only for trees, needs an assumption on Δ" });
    const status = el("p", { class: "bib-status", "aria-live": "polite" });
    const submit = el("button", { type: "submit", class: "bib-save", text: "Open GitHub issue ↗" });
    const cancel = el("button", { type: "button", class: "bib-cancel", text: "Cancel" });
    cancel.addEventListener("click", close);

    const form = el("form", { class: "bib-form report-form missing-form", novalidate: "" }, [
      el("p", { class: "missing-heading", text: `Report a missing ${noun} for ${name}` }),
      field("Link to the paper (required)", link),
      el("div", { class: "missing-pair" }, [field("Reference in the paper", reference), field("Runtime", runtime)]),
      field("Model", model),
      field("Comments", comments),
      el("p", { class: "report-note", text: REPORT_NOTE }),
      el("div", { class: "bib-actions" }, [submit, cancel, status]),
    ]);

    form.addEventListener("submit", (e) => {
      e.preventDefault();
      const url = link.value.trim();
      let ok = false;
      try { ok = /^https?:$/.test(new URL(url).protocol); } catch (err) { ok = false; }
      if (!ok) { status.textContent = "Enter the link to the paper (starting with https://)."; link.focus(); return; }
      const val = (x) => x.value.trim();
      const modelText = model.value === "other" ? "Other (see comments)" : model.value;
      const title = `[Missing ${noun}] ${name}${val(runtime) ? `: ${val(runtime)}` : ""}`;
      const body = [
        [
          `**Problem:** ${name} (${location.origin}${location.pathname})`,
          `**Missing:** ${noun}`,
          `**Paper:** ${url}`,
          ...(val(reference) ? [`**Reference in the paper:** ${val(reference)}`] : []),
          ...(val(runtime) ? [`**Runtime:** ${val(runtime)}`] : []),
          ...(modelText ? [`**Model:** ${modelText}`] : []),
        ].join("  \n"),
        ...(val(comments) ? [`### Comments\n\n${val(comments)}`] : []),
      ].join("\n\n");
      openIssue(newIssueUrl(title, body), status);
    });
    return { form, focus: () => link.focus() };
  }

  // The data a report about result r carries.
  function resultReportInfo(r) {
    const sources = (r.sources || []).map((s) => {
      const p = data.papers[s.paper];
      const name = s.name ? `${s.name} (${s.url})${s.ai_generated ? ", AI-generated" : ""}`
        : p ? `${p.label}, “${p.title}”` : s.paper;
      return [name, s.reference].filter(Boolean).join(", ");
    });
    const first = r.sources && r.sources[0] && sourceLabel(r.sources[0]);
    return {
      kind: "results", id: r.id, kindName: "Result", what: "this result", yaml: toYaml(r),
      title: first ? `${r.title} (${first})` : r.title,
      details: [
        `**Problem:** ${problemInfo(r.problem).name}${r.variant ? ` (${r.variant})` : ""}`
          + ` · ${r.bound === "lower" ? "lower bound" : "algorithm"} · ${r.model} · ${r.randomness} · ${GRAPH_CLASSES[r.graph_class] || humanize(r.graph_class)}`,
        `**Runtime:** $${r.runtime.latex}$`,
        ...(r.discrepancy ? [`**Discrepancy:** $${r.discrepancy.latex}$`] : []),
        ...(r.criterion ? [`**Criterion:** $${r.criterion.latex}$ (${r.criterion.class})`] : []),
        ...(sources.length ? [`**Source:** ${sources.join("; ")}`] : []),
      ],
    };
  }

  // Open (or close) the report form for result r in a table row below its row `tr`.
  function toggleResultReport(r, tr, btn) {
    const next = tr.nextElementSibling;
    if (next && next.classList.contains("edit-row")) {
      next.remove();
      btn.setAttribute("aria-expanded", "false");
      return;
    }
    btn.setAttribute("aria-expanded", "true");
    const close = () => { row.remove(); btn.setAttribute("aria-expanded", "false"); btn.focus(); };
    const { form, focus } = reportForm(resultReportInfo(r), close);
    form.classList.add("result-form");
    const row = el("tr", { class: "edit-row" }, [el("td", { colspan: String(tr.children.length) }, [form])]);
    tr.after(row);
    focus();
  }

  // The data a report about reduction r carries.
  function reductionReportInfo(r) {
    const side = (s) => `${problemInfo(s.problem).name}${s.colors ? ` ($${s.colors.latex}$ colors)` : ""}`
      + `${s.criterion ? ` ($${s.criterion.latex}$)` : ""}`;
    const sources = (r.sources || []).map((s) => {
      const p = data.papers[s.paper];
      const name = s.name ? `${s.name} (${s.url})` : p ? `${p.label}, “${p.title}”` : s.paper;
      return [name, s.reference].filter(Boolean).join(", ");
    });
    const g = INSTANCE_GRAPHS[r.instance.graph];
    return {
      kind: "reductions", id: r.id, kindName: "Reduction", what: "this reduction", yaml: toYaml(r),
      title: `${r.title}: ${problemInfo(r.from.problem).name} to ${problemInfo(r.to.problem).name}`,
      details: [
        `**From:** ${side(r.from)} · **To:** ${side(r.to)}`,
        `**Runtime:** $${r.runtime.latex}$ · ${r.models.join(", ")}`,
        `**Instance:** ${g ? g.name : r.instance.graph}, $n' = ${r.instance.n.latex}$, $\\Delta' = ${r.instance.Delta.latex}$`,
        ...(sources.length ? [`**Source:** ${sources.join("; ")}`] : ["**Source:** folklore"]),
      ],
    };
  }

  // Open (or close) the report form for reduction r in a table row below its row `tr`.
  function toggleReductionReport(r, tr, btn) {
    const next = tr.nextElementSibling;
    if (next && next.classList.contains("edit-row")) {
      next.remove();
      btn.setAttribute("aria-expanded", "false");
      return;
    }
    btn.setAttribute("aria-expanded", "true");
    const close = () => { row.remove(); btn.setAttribute("aria-expanded", "false"); btn.focus(); };
    const { form, focus } = reportForm(reductionReportInfo(r), close);
    form.classList.add("result-form");
    const row = el("tr", { class: "edit-row" }, [el("td", { colspan: String(tr.children.length) }, [form])]);
    tr.after(row);
    focus();
  }

  // ---------- year timeline ----------

  // A to-scale timeline with a dot for every year in `years` (sorted, distinct) and two handles that snap
  // to those years. Drag a handle, click the track (moves the nearer handle), or use the arrow keys.
  // onChange(lo, hi) is called whenever the range changes.
  function buildTimeline(container, valueEl, years, onChange) {
    // The axis runs to the current year (ending in an arrow); the handles stay on years with results.
    const first = years[0], lastResult = years[years.length - 1];
    const last = Math.max(lastResult, new Date().getFullYear());
    const pos = (y) => `${(100 * (y - first)) / (last - first)}%`;
    let lo = first, hi = lastResult;

    const range = el("div", { class: "timeline-range" });
    const dots = years.map((y) => {
      const dot = el("span", { class: "timeline-dot", title: String(y) });
      dot.style.left = pos(y);
      return dot;
    });
    // Axis labels at round years, to scale (every decade, or every 5 years for short spans).
    const step = last - first > 25 ? 10 : 5;
    const axis = [];
    for (let y = Math.ceil(first / step) * step; y <= last; y += step) {
      const tick = el("span", { class: "timeline-axis", text: String(y) });
      tick.style.left = pos(y);
      axis.push(tick);
    }
    const thumb = (which) => el("span", {
      class: `timeline-thumb timeline-thumb-${which}`, role: "slider", tabindex: "0",
      "aria-label": which === "lo" ? "Earliest year" : "Latest year",
      "aria-valuemin": String(first), "aria-valuemax": String(last),
    });
    const loThumb = thumb("lo"), hiThumb = thumb("hi");
    container.replaceChildren(el("div", { class: "timeline-track" }), range, ...axis, ...dots, loThumb, hiThumb);

    function update(notify) {
      loThumb.style.left = pos(lo);
      hiThumb.style.left = pos(hi);
      range.style.left = pos(lo);
      range.style.width = `${(100 * (hi - lo)) / (last - first)}%`;
      loThumb.setAttribute("aria-valuenow", String(lo));
      hiThumb.setAttribute("aria-valuenow", String(hi));
      years.forEach((y, i) => dots[i].classList.toggle("in-range", y >= lo && y <= hi));
      valueEl.textContent = lo === hi ? String(lo) : `${lo} – ${hi}`;
      if (notify) onChange(lo, hi);
    }
    function set(which, year) {
      const next = which === "lo" ? Math.min(year, hi) : Math.max(year, lo);
      if ((which === "lo" ? lo : hi) === next) return;
      if (which === "lo") lo = next; else hi = next;
      update(true);
    }
    // The year closest to a horizontal position in the timeline.
    function yearAt(clientX) {
      const rect = container.getBoundingClientRect();
      const y = first + ((clientX - rect.left) / rect.width) * (last - first);
      return years.reduce((best, x) => (Math.abs(x - y) < Math.abs(best - y) ? x : best), years[0]);
    }
    for (const [which, t] of [["lo", loThumb], ["hi", hiThumb]]) {
      t.addEventListener("pointerdown", (e) => {
        e.preventDefault();
        t.setPointerCapture(e.pointerId);
        t.classList.add("dragging");
        const move = (ev) => set(which, yearAt(ev.clientX));
        const up = () => {
          t.classList.remove("dragging");
          t.removeEventListener("pointermove", move);
          t.removeEventListener("pointerup", up);
        };
        t.addEventListener("pointermove", move);
        t.addEventListener("pointerup", up);
      });
      t.addEventListener("keydown", (e) => {
        const i = years.indexOf(which === "lo" ? lo : hi);
        const target = { ArrowLeft: i - 1, ArrowDown: i - 1, ArrowRight: i + 1, ArrowUp: i + 1,
                         Home: 0, End: years.length - 1 }[e.key];
        if (target === undefined) return;
        e.preventDefault();
        set(which, years[Math.max(0, Math.min(years.length - 1, target))]);
      });
    }
    container.addEventListener("pointerdown", (e) => {
      if (e.target.classList.contains("timeline-thumb")) return;
      const y = yearAt(e.clientX);
      set(Math.abs(y - lo) <= Math.abs(y - hi) && !(y > hi) ? "lo" : "hi", y);
    });
    update(false);
    return {
      reset() { lo = first; hi = lastResult; update(false); onChange(lo, hi); },
    };
  }

  // ---------- landing page ----------

  function setupLanding() {
    const root = document.getElementById("problem-graph");
    if (!root) return;
    // Redraw only when the layout switches between wide screens and phones.
    let layout = null;
    const redraw = () => {
      const next = root.parentElement.getBoundingClientRect().width < 640 ? "tall" : "wide";
      if (next !== layout) { layout = next; drawProblemGraph(root, layout); }
    };
    redraw();
    window.addEventListener("resize", redraw);
  }

  // ---------- landing page: problem graph ----------

  // Island centres for a wide screen and for a phone. Network decomposition sits in the middle, the four
  // symmetry-breaking problems around it, and degree splitting (with sinkless orientation) and the LLL below.
  const GRAPH_LAYOUTS = {
    wide: {
      width: 960, height: 775, maxIsland: 200, font: 17, compass: [895, 700],
      nodes: {
        "maximal-matching": [230, 100], mis: [730, 100], "network-decomposition": [480, 285],
        "edge-coloring": [230, 450], "vertex-coloring": [730, 450],
        "degree-splitting": [330, 630], lll: [660, 655],
      },
    },
    tall: {
      width: 440, height: 860, maxIsland: 150, font: 17, loopUp: true,
      nodes: {
        "maximal-matching": [112, 125], mis: [328, 125], "network-decomposition": [220, 310],
        "edge-coloring": [112, 525], "vertex-coloring": [328, 525],
        "degree-splitting": [110, 740], lll: [310, 760],
      },
    },
  };

  // Problems drawn as the core of another problem's island: special cases of it, every instance of the inner
  // problem being one of the outer problem. The reduction between the two is left out, since the nesting shows it.
  const NESTED = { "sinkless-orientation": "degree-splitting" };

  // Per reduction pair "from>to": the results derived through it, i.e. algorithms for `from` built on a result
  // for `to`, and lower bounds for `to` built on a result for `from` (see reductionFor).
  function derivedCounts() {
    const byId = new Map(data.results.map((r) => [r.id, r]));
    const counts = new Map();
    for (const r of data.results) {
      const target = r.reduce_to && byId.get(r.reduce_to);
      if (!target) continue;
      const [from, to] = r.bound === "lower" ? [target.problem, r.problem] : [r.problem, target.problem];
      const key = `${from}>${to}`;
      if (!counts.has(key)) counts.set(key, { upper: 0, lower: 0 });
      counts.get(key)[r.bound === "lower" ? "lower" : "upper"]++;
    }
    return counts;
  }

  // The sea behind the islands: shallows along the coasts, depth contours further out and a compass rose. Each
  // contour follows all islands together, as the outline of the union of their coasts grown by its depth: a mask
  // keeps what lies within that depth of some island but not within a slightly smaller one.
  function drawSea(L, layoutName, shapes) {
    const W = L.width, H = L.height;
    const grown = (d, fill) => shapes.map((G) => svg("ellipse", { cx: G.x, cy: G.y, rx: G.rx + d, ry: G.ry + d, fill }));
    const defs = svg("defs");
    const sea = svg("g", { class: "pg-sea", "aria-hidden": "true" }, [defs, svg("g", { class: "pg-shallows" }, grown(12))]);
    [22, 40, 62, 88].forEach((d, i) => {
      const id = `pg-depth-${layoutName}-${i}`;
      defs.append(svg("mask", { id, maskUnits: "userSpaceOnUse", x: 0, y: 0, width: W, height: H },
        [...grown(d, "white"), ...grown(d - 1.2, "black")]));
      sea.append(svg("rect", { x: 0, y: 0, width: W, height: H, class: "pg-contour", mask: `url(#${id})`, opacity: 1 - i * 0.22 }));
    });
    if (L.compass) {
      const [x, y] = L.compass, r = 20;
      const needle = (a, len, cls) => {
        const p = (t, l) => `${x + Math.sin(t) * l},${y - Math.cos(t) * l}`;
        return svg("path", { class: `needle${cls ? ` ${cls}` : ""}`, d: `M${p(a, len)} L${p(a + Math.PI / 2, 4)} L${p(a - Math.PI / 2, 4)} Z` });
      };
      sea.append(svg("g", { class: "pg-compass" }, [
        svg("circle", { cx: x, cy: y, r }),
        svg("circle", { cx: x, cy: y, r: r - 4 }),
        ...[1, 3, 5, 7].map((k) => needle(k * Math.PI / 4, r * 0.6)),
        needle(Math.PI / 2, r + 4), needle(Math.PI, r + 4), needle(-Math.PI / 2, r + 4),
        needle(0, r + 4, "is-north"),
        svg("text", { x, y: y - r - 9, "text-anchor": "middle", text: "N" }),
      ]));
    }
    return sea;
  }

  // A small sailing ship seen from the side, bow to the right, its waterline on y = 0.
  const ship = () => svg("g", { class: "pg-ship", opacity: 0 }, [
    svg("path", { class: "sail", d: "M0.7 -11 L0.7 -2.6 L6.8 -2.6 Z M-0.7 -9 L-0.7 -2.6 L-5.6 -2.6 Z" }),
    svg("path", { class: "mast", d: "M0 -11.6 L0 -1" }),
    svg("path", { class: "hull", d: "M-7.6 -1.2 L7.8 -1.2 L4.8 2.8 L-5.6 2.8 Z" }),
  ]);

  // Ships sailing the lanes, evenly spaced, at the same speed everywhere, so that longer lanes take longer to
  // cross. They fade in leaving port and out arriving, and face the way they sail. With reduced motion they stay
  // put along their lanes; off screen they rest.
  function sailShips(root, lanes) {
    if (root.stopShips) root.stopShips();
    const items = lanes.filter((l) => l.ships.length).map((l) => ({ ...l, len: l.path.getTotalLength() }));
    const SPEED = 26;                                  // viewBox units per second
    const still = window.matchMedia("(prefers-reduced-motion: reduce)");
    const place = (seconds) => {
      for (const { path, ships, len } of items) {
        ships.forEach((s, i) => {
          const t = still.matches ? (i + 0.5) / ships.length : (seconds * SPEED / len + i / ships.length) % 1;
          const l = t * len, p = path.getPointAtLength(l);
          const ahead = path.getPointAtLength(Math.min(len, l + 2)), behind = path.getPointAtLength(Math.max(0, l - 2));
          const fade = still.matches ? 1 : Math.max(0, Math.min(1, t / 0.06, (1 - t) / 0.06));
          s.setAttribute("transform", `translate(${p.x.toFixed(1)} ${p.y.toFixed(1)}) scale(${ahead.x < behind.x ? -1 : 1} 1)`);
          s.setAttribute("opacity", fade.toFixed(2));
        });
      }
    };
    let frame = 0, visible = true;
    const start = performance.now();
    const tick = (now) => { place((now - start) / 1000); frame = requestAnimationFrame(tick); };
    const run = () => {
      cancelAnimationFrame(frame);
      if (still.matches || !visible) place((performance.now() - start) / 1000);
      else frame = requestAnimationFrame(tick);
    };
    const io = new IntersectionObserver(([e]) => { visible = e.isIntersecting; run(); });
    io.observe(root);
    still.addEventListener("change", run);
    root.stopShips = () => { cancelAnimationFrame(frame); io.disconnect(); still.removeEventListener("change", run); };
    place(0);
    run();
  }

  function drawProblemGraph(root, layoutName) {
    const L = GRAPH_LAYOUTS[layoutName];
    const plural = (n, word) => `${n} ${word}${n === 1 ? "" : "s"}`;

    // The island art and descriptions live in the page, in <template id="problem-islands">.
    const islands = {};
    for (const card of document.getElementById("problem-islands").content.querySelectorAll(".problem-card")) {
      islands[card.querySelector("[data-count]").dataset.count] = {
        href: card.getAttribute("href"),
        art: card.querySelector("svg"),
        title: card.querySelector(".card-title").textContent,
        desc: card.querySelector(".card-desc").textContent,
      };
    }

    // Island area proportional to the number of results.
    const total = {};
    for (const r of data.results) total[r.problem] = (total[r.problem] || 0) + 1;
    const maxTotal = Math.max(1, ...Object.values(total));
    const geo = {};                                    // centre and ellipse radii used to attach arrows
    const coresOf = (id) => Object.keys(NESTED).filter((inner) => NESTED[inner] === id);
    // A disc with the same area as the land of an ordinary island for t results.
    const discRadius = (t) => Math.max(20, 0.352 * L.maxIsland * Math.sqrt(t / maxTotal));
    for (const [id, [x, y]] of Object.entries(L.nodes)) {
      const cores = coresOf(id);
      if (cores.length) {
        // A ring around its cores: the whole disc counts the results of the outer problem and of its cores.
        const R = discRadius(cores.reduce((s, c) => s + (total[c] || 0), total[id] || 0));
        geo[id] = { x, y, w: 2 * R, h: 2 * R, rx: R, ry: R, ring: true };
        for (const c of cores) {
          const r = discRadius(total[c] || 0);
          geo[c] = { x, y, w: 2 * r, h: 2 * r, rx: r, ry: r, core: id };
        }
        continue;
      }
      const w = Math.max(56, L.maxIsland * Math.sqrt((total[id] || 0) / maxTotal)), h = w * 100 / 140;
      geo[id] = { x, y, w, h, rx: w * 0.43, ry: h * 0.41 };
    }

    // Arrows: one per reduction pair (from, to), as on the Reductions page.
    const counts = derivedCounts();
    const pairs = new Map();
    for (const r of data.reductions || []) {
      if (!geo[r.from.problem] || !geo[r.to.problem]) continue;
      if (NESTED[r.from.problem] === r.to.problem) continue;
      const key = `${r.from.problem}>${r.to.problem}`;
      if (!pairs.has(key)) pairs.set(key, []);
      pairs.get(key).push(r);
    }
    const cx = L.width / 2, cy = L.height / 2;
    const lanes = [];                                  // the ships on each lane, for sailShips

    const arrows = svg("g", { class: "pg-arrows" });
    const nodes = svg("g", { class: "pg-nodes" });
    // Arrows from or to a core cross the ring around it, so they go on top of the islands.
    const coreArrows = svg("g", { class: "pg-arrows" });
    root.setAttribute("viewBox", `0 0 ${L.width} ${L.height}`);
    root.replaceChildren(drawSea(L, layoutName, Object.values(geo).filter((G) => !G.core)), arrows, nodes, coreArrows);

    const summaryOf = (id) => {
      const results = data.results.filter((r) => r.problem === id);
      const lower = results.filter((r) => r.bound === "lower").length;
      return { n: results.length, text: [plural(results.length - lower, "algorithm"), lower && plural(lower, "lower bound")].filter(Boolean).join(" · ") };
    };
    // A problem's name and result count, centred below y; returns the box around both.
    const addLabel = (parent, x, y, title, n) => {
      const name = svg("text", { x, y, class: "pg-name", "text-anchor": "middle", "font-size": L.font, text: title });
      const count = svg("text", { x, y: y + L.font * 1.15, class: "pg-total", "text-anchor": "middle",
        "font-size": L.font * 0.8, text: plural(n, "result") });
      parent.append(name, count);
      const a = name.getBBox(), b = count.getBBox();
      return { x0: Math.min(a.x, b.x) - 6, x1: Math.max(a.x + a.width, b.x + b.width) + 6, y0: a.y - 2, y1: b.y + b.height + 4, name: a };
    };
    const node = (id, isl, s, children) => svg("a", {
      href: isl.href, class: "pg-node", "data-problem": id, "aria-label": `${isl.title}: ${s.text}`,
    }, [svg("title", { text: `${isl.title}\n${isl.desc}\n${s.text}` }), ...children]);

    for (const [id, G] of Object.entries(geo)) {
      const isl = islands[id];
      if (!isl || G.core) continue;
      const s = summaryOf(id);
      if (!G.ring) {
        const art = isl.art.cloneNode(true);
        art.setAttribute("class", "pg-island");
        for (const [k, v] of Object.entries({ x: G.x - G.w / 2, y: G.y - G.h / 2, width: G.w, height: G.h })) art.setAttribute(k, v);
        const a = node(id, isl, s, [art]);
        nodes.append(a);
        // The label box, which arrows keep clear of as well.
        G.label = addLabel(a, G.x, G.y + G.h / 2 + L.font * 0.6, isl.title, s.n);
        continue;
      }

      // A ring around its cores, with a cycle split in two colors along it: every node has one edge of each.
      const R = G.rx, cores = coresOf(id).filter((c) => islands[c]);
      const r = Math.max(...cores.map((c) => geo[c].rx)), m = (R + r) / 2, k = 8;
      const at = (i) => [G.x + m * Math.cos(2 * Math.PI * i / k - Math.PI / 2), G.y + m * Math.sin(2 * Math.PI * i / k - Math.PI / 2)];
      const ring = svg("g", { class: "pg-island" }, [
        svg("circle", { cx: G.x, cy: G.y, r: R, class: "map-land" }),
        svg("circle", { cx: G.x, cy: G.y, r: R - 5, class: "map-shore" }),
        svg("g", { class: "map-graph" }, [
          ...Array.from({ length: k }, (_, i) => svg("path", {
            d: `M${at(i)} A${m} ${m} 0 0 1 ${at(i + 1)}`, class: `edge ${i % 2 ? "e2" : "e1"}`,
          })),
          ...Array.from({ length: k }, (_, i) => svg("circle", { cx: at(i)[0], cy: at(i)[1], r: 4.5, class: "node" })),
        ]),
      ]);
      const outer = node(id, isl, s, [ring]);
      nodes.append(outer);

      // The labels below, the outer problem first, each marked by a ring or a disc as in the island.
      let y = G.y + R + L.font * 1.2;
      const boxes = [];
      const mark = (parent, box, core) => {
        const cx = box.name.x - 11, cy = box.name.y + box.name.height / 2 + 1;
        parent.append(svg("circle", { cx, cy, r: 5.5, class: core ? "pg-mark is-core" : "pg-mark" }));
        box.x0 = Math.min(box.x0, cx - 9);
      };
      const own = addLabel(outer, G.x, y, isl.title, s.n);
      mark(outer, own, false);
      boxes.push(own);
      for (const c of cores) {
        const C = geo[c], ci = islands[c], cs = summaryOf(c);
        // The core: a lagoon-coloured disc with the problem's own figure, scaled to fit.
        const art = ci.art.cloneNode(true);
        art.setAttribute("class", "pg-island");
        art.querySelectorAll(".map-land, .map-shore").forEach((e) => e.remove());
        // The figures sit in the middle of their cards: crop the viewBox to the figure.
        const [vx, vy, vw, vh] = art.getAttribute("viewBox").split(/\s+/).map(Number);
        const side = C.rx * 1.9;
        art.setAttribute("viewBox", `${vx + vw * 0.23} ${vy + vh * 0.13} ${vw * 0.54} ${vh * 0.7}`);
        for (const [kk, v] of Object.entries({ x: C.x - side / 2, y: C.y - side / 2, width: side, height: side })) art.setAttribute(kk, v);
        const inner = node(c, ci, cs, [
          svg("g", { class: "pg-island" }, [svg("circle", { cx: C.x, cy: C.y, r: C.rx, class: "map-land pg-core" })]), art,
        ]);
        nodes.append(inner);
        y = boxes[boxes.length - 1].y1 + L.font * 0.9;
        const box = addLabel(inner, G.x, y, ci.title, cs.n);
        mark(inner, box, true);
        boxes.push(box);
      }
      // Arrows keep clear of all the labels; a core's own arrows start at the core.
      G.label = { x0: Math.min(...boxes.map((b) => b.x0)), x1: Math.max(...boxes.map((b) => b.x1)), y0: boxes[0].y0, y1: boxes[boxes.length - 1].y1 };
    }

    // Distance from an island's centre to the edge of island-plus-label in direction (ux, uy), |u| = 1.
    const reach = (G, ux, uy) => {
      let t = 1 / Math.hypot(ux / G.rx, uy / G.ry);
      const R = G.label;
      if (R) {
        let lo = -Infinity, hi = Infinity;
        for (const [o, u, a, b] of [[G.x, ux, R.x0, R.x1], [G.y, uy, R.y0, R.y1]]) {
          if (Math.abs(u) < 1e-9) { if (o < a || o > b) hi = -Infinity; continue; }
          const t1 = (a - o) / u, t2 = (b - o) / u;
          lo = Math.max(lo, Math.min(t1, t2)); hi = Math.min(hi, Math.max(t1, t2));
        }
        if (lo <= hi && hi > 0) t = Math.max(t, hi);
      }
      return t;
    };

    for (const [key, list] of pairs) {
      const [from, to] = key.split(">");
      const c = counts.get(key) || { upper: 0, lower: 0 }, n = c.upper + c.lower;
      const head = { len: 9, half: 4.5 };
      const A = geo[from], B = geo[to];
      let d, tip, dir, mid;
      if (from === to) {
        // Reduction within one problem (e.g. shattering): a loop on the outer side, tilted up, away from the label
        // (on a phone diagonally up, since there is no room at the sides).
        const tilt = L.loopUp ? 0.8 : 0.3;
        const ang = A.x < cx ? Math.PI + tilt : -tilt;
        const at = (t, extra = 0) => {
          const ux = Math.cos(t), uy = Math.sin(t), r = 1 / Math.hypot(ux / A.rx, uy / A.ry) + extra;
          return [A.x + ux * r, A.y + uy * r];
        };
        const s = at(ang - 0.45, 3), e = at(ang + 0.45, 3 + head.len);
        const c1 = at(ang - 0.7, 75), c2 = at(ang + 0.7, 75);
        tip = at(ang + 0.45, 3);
        dir = [tip[0] - c2[0], tip[1] - c2[1]];
        d = `M${s} C${c1} ${c2} ${e}`;
        mid = [0, 1].map((i) => (s[i] + 3 * c1[i] + 3 * c2[i] + e[i]) / 8);
      } else {
        // A gentle curve, bending to the right of its direction, so that A→B and B→A do not overlap.
        const dx = B.x - A.x, dy = B.y - A.y, len = Math.hypot(dx, dy);
        const nx = -dy / len, ny = dx / len;
        // Around the middle island, or a layout's own bend (negative: to the left) past an island in the way.
        const bend = ((L.bends || {})[key] ?? (key === "vertex-coloring>maximal-matching" ? 0.2 : 0.09)) * len;
        const ctrl = [A.x + dx / 2 - nx * bend * 2, A.y + dy / 2 - ny * bend * 2];
        // Where the curve leaves / reaches an island: towards the control point, just outside island and label.
        const rim = (G, gap) => {
          const vx = ctrl[0] - G.x, vy = ctrl[1] - G.y, l = Math.hypot(vx, vy), r = reach(G, vx / l, vy / l) + gap;
          return [G.x + vx / l * r, G.y + vy / l * r];
        };
        const s = rim(A, 4);
        tip = rim(B, 4);
        dir = [tip[0] - ctrl[0], tip[1] - ctrl[1]];
        const dl = Math.hypot(...dir);
        const e = [tip[0] - dir[0] / dl * head.len * 0.8, tip[1] - dir[1] / dl * head.len * 0.8];
        d = `M${s} Q${ctrl} ${e}`;
        mid = [(s[0] + 2 * ctrl[0] + e[0]) / 4, (s[1] + 2 * ctrl[1] + e[1]) / 4];
      }
      const dl = Math.hypot(...dir), ux = dir[0] / dl, uy = dir[1] / dl;
      const base = [tip[0] - ux * head.len, tip[1] - uy * head.len];
      const headPath = `M${tip} L${base[0] - uy * head.half},${base[1] + ux * head.half} `
        + `L${base[0] + uy * head.half},${base[1] - ux * head.half} Z`;

      const name = (id) => problemInfo(id).name;
      const what = [c.upper && plural(c.upper, "algorithm"), c.lower && plural(c.lower, "lower bound")].filter(Boolean);
      const title = `${from === to ? `${name(from)} → ${name(from)}` : `${name(from)} reduces to ${name(to)}`}\n`
        + (n ? `${what.join(" and ")} derived this way` : "No results derived this way yet")
        + `\n${list.map((r) => r.title).join(", ")}`;
      // A dotted shipping lane, with one ship for every result derived through the reduction.
      const shaft = svg("path", { d, class: "shaft" });
      const ships = Array.from({ length: n }, ship);
      lanes.push({ path: shaft, ships });
      (A.core || B.core ? coreArrows : arrows).append(svg("a", {
        href: `reductions.html#${list[0].id}`, class: `pg-arrow${n ? "" : " is-empty"}`,
        "data-from": from, "data-to": to, "aria-label": title.replace(/\n/g, ". "),
      }, [
        svg("title", { text: title }),
        svg("path", { d, class: "hit" }),
        shaft,
        svg("path", { d: headPath, class: "head" }),
        svg("g", { class: "pg-ships" }, ships),
        ...(n ? [svg("text", { x: mid[0], y: mid[1] + 5, class: "pg-count", "text-anchor": "middle", text: n })] : []),
      ]));
    }
    sailShips(root, lanes);

    // Hovering an island highlights its reductions.
    // A core and the ring around it count as connected.
    const allArrows = [...arrows.children, ...coreArrows.children];
    const focus = (id) => {
      root.classList.toggle("is-focused", !!id);
      for (const a of allArrows) a.classList.toggle("is-on", a.dataset.from === id || a.dataset.to === id);
      for (const nd of nodes.children) {
        const p = nd.dataset.problem;
        nd.classList.toggle("is-on", p === id || NESTED[p] === id || NESTED[id] === p
          || allArrows.some((a) => a.classList.contains("is-on") && (a.dataset.from === p || a.dataset.to === p)));
      }
    };
    for (const nd of nodes.children) {
      nd.addEventListener("mouseenter", () => focus(nd.dataset.problem));
      nd.addEventListener("mouseleave", () => focus(null));
      nd.addEventListener("focus", () => focus(nd.dataset.problem));
      nd.addEventListener("blur", () => focus(null));
    }
  }

  // ---------- problem page ----------

  function setupProblem() {
    const STOPS = [null, ...A.REGIMES.filter((r) => r.slider)];   // index 0: Delta arbitrary
    // The filters start out with all graph classes, all colors and all years, and per table with the randomness
    // and model in DEFAULTS. Algorithms start deterministic (the randomness filter is exact for them); lower
    // bounds start with the setting that lists all of them.
    // Results that rely on assumptions are always listed; the assumptions show in the Graph class column.
    const DEFAULTS = {
      upper: { randomness: "deterministic", model: "LOCAL", graphClass: "all", variant: "directed" },   // LOCAL also lists CONGEST algorithms
      lower: { randomness: "deterministic", model: "CONGEST", graphClass: "all", variant: "directed" }, // also lists randomized / LOCAL bounds
    };
    const state = {
      bound: "upper",                   // table shown: "upper" (algorithms) or "lower" (lower bounds)
      ...DEFAULTS.upper, sort: "year-desc", stop: 0,
      colors: null,                     // COLOR_TREE id, for coloring problems
      colorsExact: false,               // false: at most that palette; true: exactly that palette
      onlyBest: false,                  // hide results that are not state of the art under the filters
      diameter: "all",                  // network decomposition: "all" or "strong" diameter only
      yearLo: -Infinity, yearHi: Infinity,   // year range of the shown (and compared) results
      view: "tables",                   // "tables" or "evolution" (the chart of the state of the art over time)
    };

    const hasColors = data.results.some((r) => r.problem === PROBLEM && r.colors);
    // Network decomposition: runtimes depend on n only, and a result has colors and a cluster diameter.
    // There is no Delta slider; a result is state of the art if no other result is at least as good in
    // runtime, colors, diameter and diameter type at once (and better in one of them).
    const hasDecomp = data.results.some((r) => r.problem === PROBLEM && r.decomposition);
    // Degree splitting: a discrepancy column, and a filter for the directed or undirected variant.
    const hasDiscrepancy = data.results.some((r) => r.problem === PROBLEM && r.discrepancy);
    const hasVariant = data.results.some((r) => r.problem === PROBLEM && r.variant);
    const hasBestColumn = !hasDecomp && tableOptions.bestColumn;
    const CONST = A.REGIMES.find((g) => g.id === "const");
    const decompTerms = new Map();
    for (const r of data.results.filter((x) => x.problem === PROBLEM && x.decomposition)) {
      decompTerms.set(r.id, {
        colors: A.simplify(r.decomposition.colors.expr, CONST),
        diameter: A.simplify(r.decomposition.diameter.expr, CONST),
      });
    }

    const colorNode = (r) => colorNodeOf(PROBLEM, r);
    const inColorOption = (r, id) => inColorOptionOf(PROBLEM, r, id);

    // Filters show every result of the current table that holds in the chosen setting (see appliesTo).
    const isLower = () => state.bound === "lower";
    // Algorithms: exactly the chosen kind. Lower bounds: every bound that holds for it (randomized ones also
    // hold for deterministic algorithms).
    const randomnessMatch = (r, v) => (isLower() ? RANDOMNESS_RANK[r.randomness] >= RANDOMNESS_RANK[v]
      : r.randomness === v);
    const modelMatch = (r, v) => (isLower() ? MODEL_RANK[r.model] >= MODEL_RANK[v] : MODEL_RANK[r.model] <= MODEL_RANK[v]);
    // Graph classes are exact in both tables: "General graphs" lists only results stated for general graphs.
    const classMatch = (r, c) => r.graph_class === c;

    const results = data.results.filter((r) => r.problem === PROBLEM);

    // result id -> regime id -> {term, latex} | {error} | {na}. Also holds each regime shifted up and down by a
    // lower-order factor (ids "<id>+" and "<id>-", see Asymptotics.shifted), used to place crossovers.
    const SHIFTED = A.REGIMES.flatMap((g) => [1, -1].map((dir) => ({ base: g, regime: A.shifted(g, dir) })))
      .filter((s) => s.regime);
    const simplified = new Map();
    for (const r of results) {
      const allowed = allowedRegimes(r);
      const m = new Map();
      for (const g of A.REGIMES) {
        m.set(g.id, allowed && !allowed.includes(g.id) ? { na: true } : A.simplify(r.runtime.expr, g));
      }
      for (const { base, regime } of SHIFTED) {
        m.set(regime.id, allowed && !allowed.includes(base.id) ? { na: true } : A.simplify(r.runtime.expr, regime));
      }
      simplified.set(r.id, m);
    }
    const usable = (s) => !s.error && !s.na;

    // result id -> Set of regime ids where no applicable result *among the filtered results* is strictly
    // faster. Recomputed on every render, so the state of the art always fits the active filters.
    let bestIn = new Map();

    // Pareto version for network decomposition: r is state of the art unless some applicable s is at least
    // as good in runtime, colors and diameter (strong diameter counting as at least as good as weak),
    // and strictly better in one of them.
    function computeParetoBest(pool) {
      const cmp = (a, b) => (a && b && usable(a) && usable(b) ? A.compare(a.term, b.term) : null);
      const best = new Map();
      for (const r of pool) {
        const mine = { runtime: simplified.get(r.id).get(CONST.id), ...decompTerms.get(r.id) };
        const dominated = pool.some((s) => {
          if (s === r || !appliesTo(s, r)) return false;
          if (s.decomposition.diameter_type === "weak" && r.decomposition.diameter_type === "strong") return false;
          const theirs = { runtime: simplified.get(s.id).get(CONST.id), ...decompTerms.get(s.id) };
          const diffs = ["runtime", "colors", "diameter"].map((k) => cmp(theirs[k], mine[k]));
          if (diffs.some((d) => d === null || d > 0)) return false;
          const strongerType = s.decomposition.diameter_type === "strong" && r.decomposition.diameter_type === "weak";
          return diffs.some((d) => d < 0) || strongerType;
        });
        best.set(r.id, new Set(r.bound === "upper" && r.graph_class === "general" && !dominated ? ["pareto"] : []));
      }
      return best;
    }

    // The setting a listed result is judged in: the model and randomness the filters choose (e.g. a CONGEST
    // algorithm listed under LOCAL competes with LOCAL algorithms). Algorithms keep their own graph class (only
    // those for general graphs are ranked); lower bounds are judged for the chosen class, or for general graphs
    // when all classes are shown, so that e.g. a bound for cycles competes with one for trees.
    function settingOf(r) {
      const graph_class = r.bound === "lower" ? (state.graphClass === "all" ? "general" : state.graphClass) : r.graph_class;
      // `colors` explicitly: for the LLL it is the non-enumerable palette of the criterion, which a spread drops.
      return { ...r, colors: r.colors, graph_class, model: state.model, randomness: state.randomness };
    }

    const TRIVIAL = A.simplify("1", CONST).term;
    // Dependence of a runtime on eps for fixed n and Delta, or null if it cannot be determined.
    const epsTerms = new Map();
    const epsTerm = (r) => {
      if (!epsTerms.has(r.id)) {
        const d = A.epsDependence(r.runtime.expr);
        epsTerms.set(r.id, d.error ? null : d.term);
      }
      return epsTerms.get(r.id);
    };
    // Is algorithm s better than r in its dependence on eps?
    const betterInEps = (s, r) => {
      const a = epsTerm(s), b = epsTerm(r);
      return Boolean(a && b && A.compare(a, b) < 0);
    };
    // Compare two terms ignoring the polylog factor an O~ hides (e.g. O~(log^{5/3} n) vs O(log^{5/3} n) tie).
    const compareLead = A.compareLead;
    // result id -> Set of "<regime id>+" / "<regime id>-" where it is beaten but the crossover lies at that
    // regime up to lower-order factors: it is only beaten by an O~ factor there, or it is best once Delta moves
    // up (+) or down (-) by a lower-order factor (e.g. O(log^2 Delta log n) against O(sqrt(Delta)) at
    // Delta = log^2 n). Such a regime bounds its range (bestRanges) when its best range lies on that side, so
    // a crossover at a sampled value of Delta is reported there and not one sample later.
    let nearIn = new Map();

    function computeBest(pool) {
      if (hasDecomp) return computeParetoBest(pool);
      const best = new Map();
      nearIn = new Map();
      for (const r of pool) {
        const set = new Set();
        const near = new Set();
        best.set(r.id, set);
        nearIn.set(r.id, near);
        // Algorithms are only ranked for general graphs; lower bounds for every class, since a bound for a
        // smaller class is a stronger statement.
        if (r.bound === "upper" && r.graph_class !== "general") continue;
        const better = r.bound === "lower" ? 1 : -1;      // a lower bound is better when it is larger
        const setting = settingOf(r);
        for (const g of A.REGIMES) {
          const mine = simplified.get(r.id).get(g.id);
          if (!usable(mine)) continue;
          if (r.bound === "lower" && A.compare(mine.term, TRIVIAL) <= 0) continue;   // Omega(1) says nothing
          const competing = pool.filter((s) => s !== r && appliesTo(s, setting));
          const rivalsAt = (id) => competing.filter((s) => usable(simplified.get(s.id).get(id)))
            .map((s) => simplified.get(s.id).get(id).term);
          const rivals = rivalsAt(g.id);
          if (!rivals.some((t) => A.compare(t, mine.term) === better)) { set.add(g.id); continue; }
          const onlyTilde = !rivals.some((t) => compareLead(t, mine.term) === better);
          for (const id of [`${g.id}+`, `${g.id}-`]) {
            const moved = simplified.get(r.id).get(id);   // undefined for constant Delta, which is not moved
            const bestMoved = moved && usable(moved) && !rivalsAt(id).some((t) => A.compare(t, moved.term) === better);
            if (onlyTilde || bestMoved) near.add(id);
          }
        }
      }
      // Second pass: a result that is best somewhere only through ties (e.g. O(Delta^2 + log* n) next to
      // O(sqrt(Delta) + log* n), which both give log* n for constant Delta) is not state of the art when another
      // applicable result dominates it: at least as good at every sampled Delta where it holds, and better at one.
      // Such a rival is itself best wherever the dominated result is, so it is enough to look for any dominator.
      for (const r of pool) {
        if (!best.get(r.id).size && !nearIn.get(r.id).size) continue;
        const better = r.bound === "lower" ? 1 : -1;
        const setting = settingOf(r);
        const mine = simplified.get(r.id);
        const dominated = pool.some((s) => {
          if (s === r || !appliesTo(s, setting)) return false;
          const theirs = simplified.get(s.id);
          let strict = false;
          for (const g of A.REGIMES) {
            if (!usable(mine.get(g.id))) continue;
            if (!usable(theirs.get(g.id))) return false;     // s does not cover a Delta that r covers
            const c = A.compare(theirs.get(g.id).term, mine.get(g.id).term);
            if (c === -better) return false;
            if (c === better) strict = true;
          }
          // A tie at every Delta is broken by the dependence on eps, where the problem asks for it.
          if (!strict && tableOptions.epsTiebreak && r.bound === "upper") return betterInEps(s, r);
          return strict;
        });
        if (dominated) {
          best.set(r.id, new Set());
          nearIn.set(r.id, new Set());
        }
      }
      return best;
    }

    // Describe the sampled regimes where a result is best as ranges of Delta.
    function bestRanges(r) {
      const set = bestIn.get(r.id) || new Set();
      const idx = A.REGIMES.map((g, i) => (set.has(g.id) ? i : -1)).filter((i) => i >= 0);
      if (!idx.length) return [];
      const allowed = allowedRegimes(r);
      const first = allowed ? A.REGIMES.findIndex((g) => allowed.includes(g.id)) : 0;
      const last = allowed ? A.REGIMES.length - 1 - [...A.REGIMES].reverse().findIndex((g) => allowed.includes(g.id)) : A.REGIMES.length - 1;
      const runs = [];
      for (const i of idx) {
        if (runs.length && runs[runs.length - 1][1] === i - 1) runs[runs.length - 1][1] = i;
        else runs.push([i, i]);
      }
      // A neighbouring sample where the result is only behind by an O~ factor is where the crossover lies.
      const near = nearIn.get(r.id) || new Set();
      // The sample below a run counts if the result wins once Delta moves up from it, the sample above if it
      // wins once Delta moves down.
      for (const run of runs) {
        if (run[0] > 0 && near.has(`${A.REGIMES[run[0] - 1].id}+`)) run[0] -= 1;
        if (run[1] < A.REGIMES.length - 1 && near.has(`${A.REGIMES[run[1] + 1].id}-`)) run[1] += 1;
      }
      return runs.map(([a, b]) => {
        const lo = A.REGIMES[a].point, hi = A.REGIMES[b].point;
        if (a === first && b === last) {
          if (!allowed) return "\\text{all } \\Delta";
          return a === b ? `\\Delta = \\Theta(${lo})` : "\\text{all admissible } \\Delta";
        }
        if (a === b) return `\\Delta = \\Theta(${lo})`;
        if (a === 0) return `\\Delta \\lesssim ${hi}`;
        if (b === A.REGIMES.length - 1) return `\\Delta \\gtrsim ${lo}`;
        return `${lo} \\lesssim \\Delta \\lesssim ${hi}`;
      });
    }

    // ---------- evolution of the state of the art ----------

    // A step chart of the best known algorithms (deterministic and randomized) and lower bounds over the years,
    // for a chosen model (LOCAL or CONGEST) and a fixed regime of Delta (Theta(1), Theta(log n) or Theta(n); root's
    // data-regime picks the first one shown). The y-axis is ordinal: one row per growth class of n that occurs, in
    // increasing order, spaced by how far apart neighbouring classes are. Runtimes below the best lower bound are
    // shaded red. Where a lower bound for a smaller Delta also holds for the chosen Delta (see LOWER_BOUNDS_CARRY_UP),
    // lower bounds are taken at their strongest regime up to it. Algorithms count if they
    // hold for general graphs (for Delta = Theta(1) also for bounded-degree graphs) under assumptions the regime
    // satisfies. Returns a function that draws the chart for its current width, or null if there is nothing to show.
    function drawEvolution(root) {
      const MODELS = ["LOCAL", "CONGEST"];
      const EVO_REGIMES = ["const", "log", "n"].map((id) => A.REGIMES.find((g) => g.id === id));
      const view = {
        model: "LOCAL",
        regime: EVO_REGIMES.find((g) => g.id === root.dataset.regime) || EVO_REGIMES[EVO_REGIMES.length - 1],
      };
      // Coloring problems also choose a palette: COLOR_TREE nodes with an exact color count, the first shown first.
      // A problem with colors but no palettes listed here gets no timeline.
      const TIMELINE_PALETTES = { "vertex-coloring": ["delta1", "delta"], "edge-coloring": ["two1", "two2", "eps"],
        lll: ["polynomial", "optimal", "exponential"] };
      const PALETTES = hasColors ? (TIMELINE_PALETTES[PROBLEM] || []).map((id) => COLOR_NODE[id]) : [null];
      if (!PALETTES.length) return null;
      view.palette = PALETTES[0];

      const paletteFits = (s, palette) => paletteFitsOf(PROBLEM, s, palette);

      // The four series for a model, a regime and a palette: steps [{year, term, latex, results}], one per year in
      // which the state of the art improved.
      function computeSeries(model, regime, palette) {
        const below = LOWER_BOUNDS_CARRY_UP.has(PROBLEM) ? A.REGIMES.slice(0, A.REGIMES.indexOf(regime) + 1) : [regime];
        // Algorithms may assume a lower bound on Delta that the regime satisfies.
        const regimeAssumptions = Object.keys(ASSUMPTION_REGIMES).filter((a) => ASSUMPTION_REGIMES[a].includes(regime.id));
        // A growing Delta exceeds any constant, so also Delta >= Delta_0 and, for a constant eps, eps > 1/Delta.
        if (regime.id !== "const") regimeAssumptions.push("max-degree-constant", "eps-greater-inverse-delta");
        const setting = (bound, randomness) => ({
          problem: PROBLEM, bound, model, randomness,
          // Lower bounds for any class hold for general graphs; with constant Delta, algorithms for bounded-degree
          // graphs (and their superclasses) apply.
          graph_class: bound === "upper" && regime.id === "const" ? "bounded-degree" : "general",
          assumptions: bound === "upper" ? regimeAssumptions : [],
        });
        const valueOf = (r) => {
          const m = simplified.get(r.id);
          if (r.bound === "upper") {
            const s = m.get(regime.id);
            if (!usable(s)) return null;
            // Every algorithm takes at least a constant number of rounds (e.g. O(log_Delta log n) for large Delta).
            return A.compare(s.term, TRIVIAL) < 0 ? { term: TRIVIAL, latex: "\\mathcal{O}(1)" } : s;
          }
          let best = null;
          for (const g of below) {
            const s = m.get(g.id);
            if (usable(s) && A.compare(s.term, TRIVIAL) > 0 && (!best || A.compare(s.term, best.term) > 0)) best = s;
          }
          return best;
        };
        function steps(bound, randomness) {
          const target = setting(bound, randomness);
          const better = bound === "lower" ? 1 : -1;
          const out = [];
          // Palettes are matched by paletteFits, not by appliesTo (which wants the same palette). A lower bound may
          // restrict Delta (handled by the regime) or give the algorithm extra input such as a 2-coloring, which only
          // makes it stronger; other assumptions leave it out.
          const lowerOk = (a) => ASSUMPTION_REGIMES[a] || a.startsWith("given-");
          const pool = results.filter((s) => s.status !== "rejected"
            && appliesTo(s, palette ? { ...target, colors: s.colors } : target)
            && paletteFits(s, palette)
            && (bound === "upper" || (s.assumptions || []).every(lowerOk)));
          for (const r of pool.sort((a, b) => a.year - b.year || a.id.localeCompare(b.id))) {
            const v = valueOf(r);
            if (!v) continue;
            const last = out[out.length - 1];
            const c = last ? A.compare(v.term, last.term) : better;
            if (c === better) {
              if (last && last.year === r.year) out.pop();
              out.push({ year: r.year, term: v.term, latex: v.latex, results: [r] });
            } else if (c === 0 && last.year === r.year) last.results.push(r);
          }
          return out;
        }
        return [
          { key: "lb-det", name: "Ruled out for deterministic algorithms", steps: steps("lower", "deterministic") },
          { key: "lb-rand", name: "Ruled out for all algorithms", steps: steps("lower", "randomized") },
          { key: "ub-det", name: "Deterministic", steps: steps("upper", "deterministic") },
          { key: "ub-rand", name: "Randomized", steps: steps("upper", "randomized") },
        ];
      }
      if (!PALETTES.some((p) => MODELS.some((m) => EVO_REGIMES.some((g) => computeSeries(m, g, p)
        .some((s) => s.steps.length))))) return null;

      // The same years in every setting, so that switching keeps the time axis in place.
      const allYears = results.map((r) => r.year);
      const first = Math.min(...allYears) - 1;
      // The axis ends with the current year (a step in year y covers y to y + 1), so the latest steps have width.
      const last = Math.max(Math.max(...allYears), new Date().getFullYear()) + 1;
      const axisLatex = (latex) => latex.replace(/^(?:\\mathcal\{O\}|\\Omega|\\Theta)\((.*)\)$/, "$1");
      // The state of a series in a year: its last step up to then, or null.
      const at = (s, year) => s.steps.filter((st) => st.year <= year).pop() || null;
      const sourceLabel = (r) => {
        const src = r.sources[0];
        const paper = src.paper && data.papers[src.paper];
        return paper ? paper.label : src.name || "";
      };
      const shortLabel = (st) => [...new Set(st.results.map((r) => sourceLabel(r).replace(/,\s*\d{4}[a-z]?$/, "")))].join(", ");

      // Rows are spaced by how far apart neighbouring growth classes are (see Asymptotics.gap).
      const TOP = 14, BOTTOM = 30, RIGHT = 104;
      const GAP = { subpoly: 30, poly: 44, superpoly: 62, exp: 84 };
      let cur = null;                   // {series, levels, levelOf, offsets, span, labels} for the chosen setting
      function compute() {
        const series = computeSeries(view.model, view.regime, view.palette);
        // Rows of the y-axis: every growth class reached, plus a constant baseline.
        const levels = [{ term: TRIVIAL, latex: "1" }];
        for (const s of series) {
          for (const st of s.steps) {
            if (!levels.some((l) => A.compare(l.term, st.term) === 0)) levels.push({ term: st.term, latex: st.latex });
          }
        }
        levels.sort((a, b) => A.compare(a.term, b.term));
        const offsets = [0];            // distance of each row above the baseline row
        for (let i = 1; i < levels.length; i++) {
          offsets.push(offsets[i - 1] + GAP[A.gap(levels[i - 1].term, levels[i].term)]);
        }
        cur = {
          series, levels, offsets, span: offsets[offsets.length - 1],
          levelOf: (t) => levels.findIndex((l) => A.compare(l.term, t) === 0),
          // Axis labels are HTML (KaTeX); their width sets the left margin.
          labels: levels.map((l) => el("div", { class: "evo-ylabel" }, [tex(axisLatex(l.latex))])),
        };
      }

      // Controls: the palette (for colorings), the model and the regime of Delta.
      const segmented = (label, options, isOn, pick) => {
        const buttons = options.map(([value, content]) => {
          const b = el("button", { type: "button", "aria-pressed": String(isOn(value)) }, [content]);
          b.addEventListener("click", () => {
            pick(value);
            for (const x of buttons) x.setAttribute("aria-pressed", String(x === b));
            update();
          });
          return b;
        });
        return el("div", { class: "evo-control", role: "group", "aria-label": label }, [
          el("span", { class: "filter-label", text: label }), el("div", { class: "segmented" }, buttons),
        ]);
      };
      const controls = el("div", { class: "evo-controls" }, [
        ...(view.palette ? [segmented(PALETTE_LABEL, PALETTES.map((p) => [p.id, tex(p.latex)]), (id) => id === view.palette.id,
          (id) => { view.palette = PALETTES.find((p) => p.id === id); })] : []),
        segmented("Model", MODELS.map((m) => [m, m]), (m) => m === view.model, (m) => { view.model = m; }),
        segmented("Max. degree Δ", EVO_REGIMES.map((g) => [g.id, tex(g.label)]), (id) => id === view.regime.id,
          (id) => { view.regime = EVO_REGIMES.find((g) => g.id === id); }),
      ]);
      const legend = el("ul", { class: "evo-legend" }, [
        el("li", {}, [el("span", { class: "evo-key evo-key-ub-det" }), "Deterministic algorithms"]),
        el("li", {}, [el("span", { class: "evo-key evo-key-ub-rand" }), "Randomized algorithms"]),
        el("li", {}, [el("span", { class: "evo-key evo-key-lb-rand" }), "Ruled out for all algorithms"]),
        el("li", {}, [el("span", { class: "evo-key evo-key-lb-det" }), "Ruled out for deterministic algorithms"]),
      ]);
      const plot = el("div", { class: "evo-plot" });
      const empty = el("p", { class: "empty", text: "No results for this setting yet.", hidden: "" });
      const scroll = el("div", { class: "evo-scroll" }, [plot]);
      const note = el("p", { class: "evo-note", text:
        "Each line follows the fastest known algorithm for general graphs in the chosen model (for Δ = Θ(1) also "
        + "algorithms for bounded-degree graphs), each red region the runtimes ruled out by the strongest known lower "
        + "bound, with runtimes simplified to functions of n. The vertical axis lists the growth classes that occur in "
        + "order. "
        + (view.palette && PROBLEM === "lll"
          ? "Algorithms for a weaker criterion count for a criterion, and lower bounds for a stronger one. A lower "
            + "bound for a smaller degree d does not carry over, since the criterion depends on d."
          : view.palette
          ? "Algorithms with fewer colors count for a palette, and lower bounds for more colors. A lower bound for a "
            + "smaller maximum degree does not carry over, since the palette grows with Δ."
          : LOWER_BOUNDS_CARRY_UP.has(PROBLEM)
            ? "Lower bounds proved for a smaller maximum degree carry over by adding a disjoint star."
            : PROBLEM === "sinkless-orientation"
              ? "A lower bound for a smaller degree does not carry over, since Δ is the minimum degree."
              : "A lower bound for a smaller maximum degree does not carry over, since the allowed discrepancy grows "
                + "with Δ.") });
      root.replaceChildren(controls, legend, scroll, empty, note);
      const tooltip = el("div", { class: "evo-tooltip", role: "status", hidden: "" });

      function draw() {
        const { series, levels, levelOf, offsets, span, labels } = cur;
        const hasData = series.some((s) => s.steps.length);
        scroll.hidden = !hasData;
        empty.hidden = hasData;
        if (!hasData) return;
        plot.replaceChildren(...labels, tooltip);
        tooltip.hidden = true;
        const left = Math.max(...labels.map((x) => x.offsetWidth)) + 14;
        const width = Math.max(plot.clientWidth, 600);
        const height = TOP + span + BOTTOM;
        const x = (year) => left + ((year - first) / (last - first)) * (width - left - RIGHT);
        const y = (i) => TOP + span - offsets[i];
        const base = y(0);
        const xEnd = x(last);
        plot.style.height = `${height}px`;
        labels.forEach((lab, i) => { lab.style.top = `${y(i)}px`; lab.style.width = `${left - 14}px`; });

        const parts = [];
        // Grid: one line per row, ticks every five years.
        for (let i = 0; i < levels.length; i++) parts.push(svg("line", { class: "evo-grid", x1: left, x2: xEnd, y1: y(i), y2: y(i) }));
        for (let yr = Math.ceil(first / 5) * 5; yr < last; yr += 5) {
          parts.push(svg("line", { class: "evo-tick", x1: x(yr), x2: x(yr), y1: base, y2: base + 5 }),
            svg("text", { class: "evo-xlabel", x: x(yr), y: base + 20 }, [String(yr)]));
        }
        // A step path through a series' steps, continued to the end of the axis.
        const stepPath = (s) => {
          let d = "";
          s.steps.forEach((st, i) => {
            const yy = y(levelOf(st.term));
            d += i === 0 ? `M${x(st.year)},${yy}` : `V${yy}`;
            d += `H${i + 1 < s.steps.length ? x(s.steps[i + 1].year) : xEnd}`;
          });
          return d;
        };
        for (const s of series.filter((t) => t.key.startsWith("lb") && t.steps.length)) {
          const d = stepPath(s);
          parts.push(svg("path", { class: `evo-area evo-${s.key}`, d: `M${x(s.steps[0].year)},${base}${d.replace(/^M[^,]+,/, "V")}V${base}Z` }),
            svg("path", { class: `evo-edge evo-${s.key}`, d }));
        }
        for (const s of series.filter((t) => t.key.startsWith("ub") && t.steps.length)) {
          parts.push(svg("path", { class: `evo-line evo-${s.key}`, d: stepPath(s) }));
        }
        // Markers and short source labels where a series improves.
        const placed = [];
        for (const s of series) {
          for (const st of s.steps) {
            const cx = x(st.year), cy = y(levelOf(st.term));
            parts.push(svg("circle", { class: `evo-dot evo-${s.key}`, cx, cy, r: s.key.startsWith("ub") ? 4.5 : 3.5 }));
            const ly = s.key.startsWith("ub") ? cy - 7 : cy + 14;
            const key = `${Math.round(cx)}:${Math.round(ly)}`;
            if (placed.includes(key)) continue;
            placed.push(key);
            parts.push(svg("text", { class: `evo-dotlabel evo-dotlabel-${s.key.slice(0, 2)}`, x: cx + 5, y: ly }, [shortLabel(st)]));
          }
        }
        // Direct labels at the right end of the algorithm lines.
        const ends = series.filter((s) => s.key.startsWith("ub") && s.steps.length)
          .map((s) => ({ s, yy: y(levelOf(s.steps[s.steps.length - 1].term)) }));
        if (ends.length === 2 && Math.abs(ends[0].yy - ends[1].yy) < 14) {
          const [hi, lo] = ends[0].yy <= ends[1].yy ? ends : [ends[1], ends[0]];
          hi.yy -= 7; lo.yy += 7;
        }
        for (const { s, yy } of ends) parts.push(svg("text", { class: "evo-endlabel", x: xEnd + 8, y: yy + 4 }, [s.name]));
        const cross = svg("line", { class: "evo-cross", x1: 0, x2: 0, y1: TOP - 6, y2: base, visibility: "hidden" });
        parts.push(cross);
        const chart = svg("svg", { class: "evo-svg", width, height, viewBox: `0 0 ${width} ${height}`, role: "img",
          "aria-labelledby": "evolution-tab" }, parts);
        plot.prepend(chart);

        // Hover: a crosshair on the nearest year, with the state of the art then.
        const yearAt = (clientX) => {
          const rect = chart.getBoundingClientRect();
          const px = clientX - rect.left;
          return Math.floor(first + ((px - left) / (width - left - RIGHT)) * (last - first));
        };
        const describe = (year) => {
          const rows = [];
          const ub = { "ub-det": "Deterministic", "ub-rand": "Randomized" };
          const lb = { "lb-det": "Lower bound, deterministic", "lb-rand": "Lower bound, randomized" };
          for (const s of [...series.slice(2), ...series.slice(0, 2)]) {
            const st = at(s, year);
            const name = ub[s.key] || lb[s.key];
            const value = st ? tex(st.latex) : el("span", { class: "evo-none", text: "none" });
            const src = st ? el("span", { class: "evo-src", text: st.results.map(sourceLabel).filter((v, i, a) => a.indexOf(v) === i).join("; ") }) : null;
            rows.push(el("tr", { class: st && st.year === year ? "is-new" : null }, [
              el("th", { scope: "row" }, [el("span", { class: `evo-key evo-key-${s.key}` }), name]),
              el("td", {}, [value]), el("td", {}, src ? [src] : []),
            ]));
          }
          return [el("div", { class: "evo-tip-year", text: String(year) }), el("table", {}, [el("tbody", {}, rows)])];
        };
        const show = (year) => {
          year = Math.max(first + 1, Math.min(last - 1, year));
          cross.setAttribute("x1", x(year));
          cross.setAttribute("x2", x(year));
          cross.setAttribute("visibility", "visible");
          tooltip.replaceChildren(...describe(year));
          tooltip.hidden = false;
          const tw = tooltip.offsetWidth;
          const px = x(year);
          tooltip.style.left = `${px + 14 + tw > plot.clientWidth ? Math.max(0, px - 14 - tw) : px + 14}px`;
          tooltip.style.top = `${TOP}px`;
        };
        const hide = () => { cross.setAttribute("visibility", "hidden"); tooltip.hidden = true; };
        chart.addEventListener("pointermove", (e) => {
          const px = e.clientX - chart.getBoundingClientRect().left;
          if (px < left - 4 || px > xEnd + 4) { hide(); return; }
          show(yearAt(e.clientX));
        });
        chart.addEventListener("pointerleave", hide);
      }

      // The chart sits in a tab that starts hidden, where nothing can be measured: draw it whenever it gets a
      // (new) width, and when the setting changes.
      let lastWidth = 0;
      const refresh = () => {
        if (plot.clientWidth && plot.clientWidth !== lastWidth) { lastWidth = plot.clientWidth; draw(); }
      };
      // The controls are only clickable while the chart is visible, so it can be measured right away.
      function update() {
        compute();
        draw();
        lastWidth = plot.clientWidth;
      }
      compute();
      new ResizeObserver(refresh).observe(plot);
      return refresh;
    }

    // ---------- table ----------

    function runtimeCell(r, regime) {
      const cell = el("td", { class: "col-runtime" });
      if (!regime) {
        cell.append(runtimeTex(r.runtime.latex));
        return cell;
      }
      const s = simplified.get(r.id).get(regime.id);
      if (s.na) {
        // The result does not hold for this Delta (its graph class or assumptions rule it out).
        cell.append(el("span", { class: "none", text: "—" }), el("span", { class: "sub", text: "Not applicable" }));
      } else if (s.error) {
        const text = /diameter/.test(s.error) ? "Depends on the diameter D" : "Could not simplify";
        cell.append(runtimeTex(r.runtime.latex), el("span", { class: "sub", text }));
      } else {
        cell.append(runtimeTex(s.latex));
        const norm = (x) => x.replace(/\s+/g, "").replace(/\\star/g, "*");
        if (norm(s.latex) !== norm(r.runtime.latex)) {
          cell.append(el("span", { class: "sub original" }, [tex(r.runtime.latex)]));
        }
      }
      return cell;
    }

    function bestCell(r) {
      const cell = el("td", { class: "col-best" });
      const ranges = bestRanges(r);
      if (!ranges.length) cell.append(el("span", { class: "none", text: "—" }));
      for (const latex of ranges) cell.append(el("div", {}, [tex(latex)]));
      return cell;
    }

    // The palette cell: a number of colors, or an LLL criterion with one line per condition (the criterion split
    // at its top-level commas, e.g. "p(ed)^{4\lambda} < 1,\ \lambda \geq 8" into two lines).
    function paletteNodes(r) {
      if (!r.criterion) return [tex(r.colors.latex)];
      const parts = [];
      let depth = 0, start = 0;
      const s = r.criterion.latex;
      for (let i = 0; i < s.length; i++) {
        if (s[i] === "{") depth++;
        else if (s[i] === "}") depth--;
        else if (s[i] === "," && depth === 0) { parts.push(s.slice(start, i)); start = i + 1; }
      }
      parts.push(s.slice(start));
      return parts.map((p) => p.replace(/^(\s|\\[ ,;:!])+/, "").trim()).filter(Boolean)
        .map((p) => el("div", { class: "criterion-line" }, [tex(p)]));
    }

    // The palette cell; for the LLL with a stripe in the color of the criterion's class.
    function criterionCell(r) {
      if (!r.criterion) return el("td", { class: "col-colors" }, r.colors ? paletteNodes(r) : []);
      const c = CRITERION_CLASSES.find((x) => x.id === r.criterion.class);
      return el("td", { class: `col-colors crit crit-${r.criterion.class}`, title: c ? `${c.name} criterion` : "" },
        paletteNodes(r));
    }

    function isBest(r, regime) {
      const set = bestIn.get(r.id) || new Set();
      return regime ? set.has(regime.id) : set.size > 0;
    }

    function row(r, regime) {
      const graphClass = el("td", { class: "col-class" }, [GRAPH_CLASSES[r.graph_class] || humanize(r.graph_class)]);
      const assumptionText = (a) => ASSUMPTIONS[a] || humanize(a);
      for (const a of r.assumptions || []) {
        if (!ASSUMPTIONS_IN_COMMENTS.has(a)) graphClass.append(el("span", { class: "sub assumption", text: assumptionText(a) }));
      }
      // Assumptions listed in ASSUMPTIONS_IN_COMMENTS lead the comment, e.g. "for d = O(log^(1/5) log n)".
      const commentAssumptions = (r.assumptions || []).filter((a) => ASSUMPTIONS_IN_COMMENTS.has(a)).map(assumptionText);
      const commentText = [...(commentAssumptions.length ? [`for ${commentAssumptions.join(", ")}`] : []),
        ...(r.comments ? [r.comments] : [])].join("; ");
      const best = isBest(r, regime);
      const yearCell = el("td", { class: "col-year" }, [String(r.year)]);
      const runtime = runtimeCell(r, regime);
      if (best) runtime.append(el("span", { class: "best-badge", text: "State of the art" }));
      const editBtn = el("button", { type: "button", class: "bib-edit-btn entry-edit", "aria-expanded": "false",
                                     title: "Edit this result", text: "Edit" });
      const reportBtn = el("button", { type: "button", class: "bib-edit-btn entry-report", "aria-expanded": "false",
                                       title: "Report an issue with this result", text: "Report an issue" });
      // The review status, shown next to "Edit" only while editing (see .status-chip in style.css).
      const status = r.status || "approved";
      const statusChip = el("span", { class: `chip status-chip status-${status}`,
                                      title: `Status: ${status}`, text: humanize(status) });
      const tr = el("tr", { id: r.id, class: [best ? "is-best" : null, `status-${status}`].filter(Boolean).join(" ") }, [
        yearCell,
        runtime,
        ...(hasColors ? [criterionCell(r)] : []),
        ...(hasDiscrepancy ? [el("td", { class: "col-colors" }, r.discrepancy ? [tex(r.discrepancy.latex)] : [])] : []),
        ...(hasDecomp ? [
          el("td", { class: "col-colors" }, r.decomposition ? [tex(r.decomposition.colors.latex)] : []),
          el("td", { class: "col-diameter" }, r.decomposition ? [
            runtimeTex(r.decomposition.diameter.latex),
            el("span", { class: `sub diameter-${r.decomposition.diameter_type}`, text: r.decomposition.diameter_type }),
          ] : []),
        ] : hasBestColumn ? [bestCell(r)] : []),
        el("td", { class: "col-model" }, [
          ...randomnessChips(r.randomness),
          modelChip(r.model),
        ]),
        graphClass,
        sourceCell(r.sources),
        el("td", { class: "col-comments" }, [reductionChips(r), ...(commentText ? commentNodes(commentText) : [])].filter(Boolean)),
        el("td", { class: "col-edit" }, [el("div", { class: "edit-stack" }, [statusChip, editBtn, reportBtn])]),
      ]);
      editBtn.addEventListener("click", () => toggleResultForm(r, tr, editBtn));
      reportBtn.addEventListener("click", () => toggleResultReport(r, tr, reportBtn));
      return tr;
    }

    function sorter(chosen) {
      const regime = chosen || (hasDecomp ? CONST : null);   // decomposition runtimes do not depend on Delta
      if (state.sort === "runtime" && regime) {
        const best = isLower() ? -1 : 1;                   // best first: fastest algorithms, largest lower bounds
        return (a, b) => {
          const sa = simplified.get(a.id).get(regime.id), sb = simplified.get(b.id).get(regime.id);
          if (!usable(sa) || !usable(sb)) return (usable(sa) ? 0 : 1) - (usable(sb) ? 0 : 1) || a.year - b.year;
          return best * A.compare(sa.term, sb.term) || a.year - b.year;
        };
      }
      const dir = state.sort === "year-desc" ? -1 : 1;
      return (a, b) => dir * (a.year - b.year) || a.id.localeCompare(b.id);
    }

    function render() {
      const regime = STOPS[state.stop];
      if (!regime && !hasDecomp && state.sort === "runtime") state.sort = "year-desc";

      // Each filter as a predicate; an option's count applies all *other* filters, so it tells how many
      // results the table would show (or gain) with that option chosen. Options without results are hidden.
      const inGroup = inColorOption;
      const FILTERS = {
        bound: (r) => r.bound === state.bound,
        randomness: (r) => randomnessMatch(r, state.randomness),
        model: (r) => modelMatch(r, state.model),
        variant: (r) => !hasVariant || r.variant === state.variant,
        colors: (r) => (state.colorsExact ? colorNode(r) === state.colors : inGroup(r, state.colors)),
        classes: (r) => state.graphClass === "all" || classMatch(r, state.graphClass),
        diameter: (r) => state.diameter === "all" || (r.decomposition && r.decomposition.diameter_type === state.diameter),
        years: (r) => r.year >= state.yearLo && r.year <= state.yearHi,
      };
      const segmentValue = (r, key) => (key === "diameter" ? r.decomposition && r.decomposition.diameter_type : r[key]);
      const without = (...skip) => results.filter((r) => Object.entries(FILTERS).every(([k, f]) => skip.includes(k) || f(r)));
      const filtered = without(null);
      // Rejected results (only bundled for review, see build_site.py) are listed but not ranked.
      bestIn = tableOptions.ranking ? computeBest(filtered.filter((r) => r.status !== "rejected")) : new Map();
      const rows = filtered.filter((r) => !state.onlyBest || isBest(r, regime)).sort(sorter(regime));

      // Options only appear when the active table has results for them. An option without results under the
      // other filters stays visible while it is selected, so the current choice can always be seen and undone.
      const inTable = results.filter((r) => r.bound === state.bound);
      const showOption = (btn, n, matches) => {
        const offered = inTable.some(matches);
        btn.hidden = !offered || (n === 0 && btn.getAttribute("aria-pressed") !== "true");
        const span = btn.querySelector(".pill-count");
        if (span) span.textContent = String(n);
      };
      for (const key of ["randomness", "model", "variant", "diameter"]) {
        const pool = without(key);
        for (const btn of section.querySelectorAll(`.segmented[data-key="${key}"] button`)) {
          const v = btn.dataset.value;
          const matches = key === "model" ? (r) => modelMatch(r, v)
            : key === "randomness" ? (r) => randomnessMatch(r, v)
              : (r) => v === "all" || segmentValue(r, key) === v;
          showOption(btn, pool.filter(matches).length, matches);
        }
      }
      const colorPool = without("colors");
      for (const btn of section.querySelectorAll("#colors-filter button")) {
        const id = btn.querySelector(".pill-count").dataset.value;
        const atMost = colorPool.filter((r) => inGroup(r, id)).length;
        const exact = colorPool.filter((r) => colorNode(r) === id).length;
        btn.dataset.exact = String(exact);
        const selected = id === state.colors;
        const single = id === "all" || COLOR_NODE[id].single;
        if (selected && !single) btn.dataset.mode = state.colorsExact ? "exact" : "atmost";
        else delete btn.dataset.mode;
        btn.title = single ? ""
          : selected && state.colorsExact ? "Exactly this palette (click again for at most)"
            : "At most this palette (click again for exactly)";
        showOption(btn, selected && state.colorsExact ? exact : atMost, (r) => inGroup(r, id));
      }
      const classPool = without("classes");
      const classFilter = document.getElementById("class-filter");
      for (const btn of classFilter.querySelectorAll("button:not(.pill-all)")) {
        const c = btn.querySelector(".pill-count").dataset.value;
        btn.setAttribute("aria-pressed", String(state.graphClass === c));
        showOption(btn, classPool.filter((r) => classMatch(r, c)).length, (r) => classMatch(r, c));
        // Lower bounds have no "General graphs" option: the bounds for general graphs are listed under All.
        if (isLower() && c === "general") btn.hidden = true;
      }
      const allClassesBtn = classFilter.querySelector(".pill-all");
      allClassesBtn.setAttribute("aria-pressed", String(state.graphClass === "all"));
      allClassesBtn.querySelector(".pill-count").textContent = String(classPool.length);
      // A filter without any option for this table disappears; so does the year filter for a single year.
      for (const item of filterBar.querySelectorAll(".filter-item[data-options]")) {
        item.hidden = !item.querySelector(".filter-popover button:not(.pill-all):not([hidden])");
      }
      // The graph class filter is also left out when its only option would list the same results as All.
      const classOptions = [...classFilter.querySelectorAll("button:not(.pill-all):not([hidden])")];
      if (state.graphClass === "all" && classOptions.length === 1
          && classPool.every((r) => classMatch(r, classOptions[0].querySelector(".pill-count").dataset.value))) {
        classFilter.closest(".filter-item").hidden = true;
      }
      for (const [bound, t] of Object.entries(timelines)) if (t) t.box.hidden = bound !== state.bound;
      const activeTimeline = timelines[state.bound];
      document.getElementById("years-group").hidden = !activeTimeline;
      if (activeTimeline) document.getElementById("timeline-value").textContent = activeTimeline.value.textContent;
      showFilterValues();

      document.getElementById("results-body").replaceChildren(...rows.map((r) => row(r, regime)));
      const empty = document.getElementById("results-empty");
      empty.hidden = rows.length > 0;
      empty.textContent = inTable.length ? "No results match these filters."
        : `No ${isLower() ? "lower bounds" : "algorithms"} for this problem yet.`;
      filterBar.hidden = !inTable.length;             // nothing to filter in an empty table
      const total = results.filter((r) => r.bound === state.bound).length;
      const noun = isLower() ? (total === 1 ? "lower bound" : "lower bounds") : (total === 1 ? "algorithm" : "algorithms");
      document.getElementById("result-count").textContent =
        rows.length === total ? `${total} ${noun}` : `${rows.length} of ${total} ${noun}`;
      for (const tab of section.querySelectorAll(".bound-tabs [role=tab][data-bound]")) {
        tab.setAttribute("aria-selected", String(state.view === "tables" && tab.dataset.bound === state.bound));
        tab.querySelector(".pill-count").textContent = String(results.filter((r) => r.bound === tab.dataset.bound).length);
      }
      document.getElementById("missing-label").textContent = `Report missing ${isLower() ? "lower bound" : "algorithm"}`;
      if (missingFor && missingFor !== state.bound) closeMissing();
      const footer = document.getElementById("footer-text");
      if (footer && !hasDecomp) {
        let text = (isLower() ? FOOTER_LOWER : FOOTER).replace(/\s+/g, " ").trim().replace(/Δ/g, DEG.symbol);
        // Without the "State of the art for" column there are no ranges to qualify.
        if (!hasBestColumn) {
          text = text.replace(/^“State of the art for” compares the (results|lower bounds) at (.*?), so the ranges shown are approximate\./,
            "The state of the art is found by comparing the $1 at $2.");
        }
        if (tableOptions.footer && !isLower()) text += ` ${tableOptions.footer}`;
        if (!tableOptions.ranking) {
          text = `${tableOptions.unrankedFooter} Choose a value of ${DEG.symbol} to see the runtimes simplified to functions of n.`;
          text += " Results obtained by a reduction from another problem say so in the Comments column (see Reductions).";
        }
        footer.textContent = text;
      }

      const yearBtn = document.getElementById("sort-year");
      const runtimeBtn = document.getElementById("sort-runtime");
      document.getElementById("sort-arrow").textContent = state.sort === "year-desc" ? "↓" : "↑";
      yearBtn.classList.toggle("active", state.sort !== "runtime");
      runtimeBtn.classList.toggle("active", state.sort === "runtime");
      runtimeBtn.disabled = !regime && !hasDecomp;
      runtimeBtn.title = hasDecomp ? "Sort by runtime" : regime ? "Sort by runtime in this regime" : `Choose a value of ${DEG.symbol} to sort by runtime`;
      if (hasDecomp) return;

      document.getElementById("regime-value").replaceChildren(
        regime ? tex(`\\Theta(${regime.point})`) : document.createTextNode("any"));
      const note = document.getElementById("regime-note");
      note.hidden = !regime || !inTable.length;
      note.replaceChildren(...(regime
        ? [document.createTextNode("Runtimes simplified to functions of n" + (tableOptions.ranking ? ". Highlighted: state of the art for " : " for ")),
           tex(`${DEG.latex} = ${regime.label}`),
           document.createTextNode(".")]
        : []));
      for (const [i, tick] of document.querySelectorAll("#regime-ticks button").entries()) {
        tick.setAttribute("aria-pressed", String(i === state.stop));
      }
    }

    // ---------- wiring ----------

    const timelines = {};             // bound -> {box, value, ctl} | null (see the year filter below)
    const colorStart = { upper: { colors: null, colorsExact: false }, lower: { colors: null, colorsExact: false } };

    const section = document.getElementById("results");
    section.setAttribute("aria-labelledby", "results-title");
    section.innerHTML = RESULTS_TEMPLATE;
    const filterBar = document.getElementById("filter-bar");

    // "Report missing algorithm / lower bound" below the table; shown on the public site only, like "Report an issue".
    const missingBtn = document.getElementById("missing-btn");
    const missingSlot = document.getElementById("missing-slot");
    let missingFor = null;            // the table ("upper" or "lower") the open form is for
    const closeMissing = () => {
      missingSlot.replaceChildren();
      missingFor = null;
      missingBtn.setAttribute("aria-expanded", "false");
    };
    missingBtn.addEventListener("click", () => {
      if (missingFor) { closeMissing(); return; }
      missingFor = state.bound;
      const { form, focus } = missingForm(PROBLEM, state.bound, () => { closeMissing(); missingBtn.focus(); });
      missingSlot.append(form);
      missingBtn.setAttribute("aria-expanded", "true");
      focus();
    });
    // Filters a problem does not have at all are dropped (colors only for colorings, diameter only for decompositions).
    if (!hasColors) document.getElementById("colors-group").remove();
    // Legend for the criterion stripes, for the LLL.
    const legend = document.getElementById("crit-legend");
    if (results.some((r) => r.criterion)) {
      legend.append(el("span", { class: "crit-legend-label", text: "Criterion" }));
      for (const c of CRITERION_CLASSES) {
        legend.append(el("span", { class: "crit-legend-item" }, [
          el("span", { class: `crit-swatch crit-${c.id}`, "aria-hidden": "true" }),
          `${c.name} `, el("span", { class: "crit-legend-formula" }, [tex(c.latex)])]));
      }
      legend.hidden = false;
    } else legend.remove();
    if (!hasDecomp) document.getElementById("diameter-group").remove();
    if (!hasVariant) document.getElementById("variant-group").remove();
    if (!hasDecomp && !hasBestColumn) document.getElementById("best-col").remove();
    if (!tableOptions.ranking) document.getElementById("only-best").closest("label").hidden = true;
    if (hasDiscrepancy) {
      document.getElementById("sort-runtime").closest("th")
        .after(el("th", { scope: "col", text: "Discrepancy" }));
    }
    if (hasColors) {
      document.getElementById("sort-runtime").closest("th")
        .after(el("th", { scope: "col", text: PALETTE_LABEL }));
    }
    if (hasDecomp) {
      // No Delta: drop the slider, its note and the "State of the art for" column; add colors and diameter.
      document.getElementById("regime-panel").remove();
      document.getElementById("regime-note").remove();
      document.getElementById("best-col").closest("table").classList.add("decomp-table");
      document.getElementById("best-col").remove();
      document.getElementById("sort-runtime").closest("th")
        .after(el("th", { scope: "col", text: "Colors" }), el("th", { scope: "col", text: "Diameter" }));
      document.getElementById("diameter-group").hidden = false;
    }

    // The current choice of each filter, shown on its toggle.
    function showFilterValues() {
      const set = (id, nodes) => { const x = document.getElementById(id); if (x) x.replaceChildren(...nodes); };
      const text = (t) => [document.createTextNode(t)];
      set("fv-randomness", text(state.randomness === "deterministic" ? "Deterministic" : "Randomized"));
      set("fv-model", text(state.model));
      set("fv-variant", text(VARIANTS[state.variant] || state.variant));
      set("fv-diameter", text(state.diameter === "strong" ? "Strong" : "All"));
      const pressedColors = section.querySelector("#colors-filter button[aria-pressed=true]");
      if (pressedColors) {
        const label = pressedColors.cloneNode(true);
        label.querySelectorAll(".pill-count").forEach((x) => x.remove());
        const mode = pressedColors.dataset.mode === "exact" ? "= " : pressedColors.dataset.mode === "atmost" ? "≤ " : "";
        set("fv-colors", [...(mode ? [document.createTextNode(mode)] : []), ...label.childNodes]);
      }
      set("fv-classes", text(state.graphClass === "all" ? "All"
        : GRAPH_CLASSES[state.graphClass] || humanize(state.graphClass)));
    }


    function closePopovers(except) {
      for (const t of filterBar.querySelectorAll(".filter-toggle")) {
        if (t === except) continue;
        t.setAttribute("aria-expanded", "false");
        document.getElementById(t.getAttribute("aria-controls")).hidden = true;
      }
    }
    filterBar.addEventListener("click", (e) => {
      const t = e.target.closest(".filter-toggle");
      if (!t) return;
      const open = t.getAttribute("aria-expanded") !== "true";
      closePopovers(t);
      t.setAttribute("aria-expanded", String(open));
      const pop = document.getElementById(t.getAttribute("aria-controls"));
      pop.hidden = !open;
      if (open) {                                         // keep the popover inside the viewport
        pop.style.left = "";
        const over = pop.getBoundingClientRect().right - (document.documentElement.clientWidth - 16);
        if (over > 0) pop.style.left = `${-Math.min(over, pop.parentElement.getBoundingClientRect().left - 16)}px`;
      }
    });
    document.addEventListener("click", (e) => { if (!e.target.closest(".filter-item")) closePopovers(); });
    document.addEventListener("keydown", (e) => {
      if (e.key !== "Escape") return;
      const open = filterBar.querySelector(".filter-toggle[aria-expanded=true]");
      closePopovers();
      if (open) open.focus();
    });

    const slider = document.getElementById("regime-slider");
    if (slider) {
    slider.max = String(STOPS.length - 1);
    const ticks = document.getElementById("regime-ticks");
    STOPS.forEach((g, i) => {
      const btn = el("button", { type: "button", "aria-pressed": "false" },
        [g ? tex(g.label) : document.createTextNode("any")]);
      btn.style.setProperty("--pos", `${(100 * i) / (STOPS.length - 1)}%`);
      btn.addEventListener("click", () => { state.stop = i; slider.value = String(i); render(); });
      ticks.append(btn);
    });
    slider.addEventListener("input", () => { state.stop = Number(slider.value); render(); });
    }

    // Colors: the options of the problem's COLOR_TREE in one row, in tree order (each option right before
    // the options it contains; siblings by `order`, else most results first).
    if (hasColors) {
      const total = (id) => results.filter((r) => inColorOption(r, id)).length;
      const colorButtons = [];
      const filterRow = document.getElementById("colors-filter");
      const build = (node) => {
        const btn = el("button", { type: "button" }, [
          node.latex ? tex(node.latex) : node.label, el("span", { class: "pill-count", "data-value": node.id }),
        ]);
        // First click: "at most" this palette (this option and everything below it). Clicking the selected
        // option again cycles to "exactly" this palette and back (skipping "exactly" when it has no results).
        btn.addEventListener("click", () => {
          if (state.colors === node.id) {
            const exactAvailable = node.id !== "all" && !node.single && Number(btn.dataset.exact) > 0;
            state.colorsExact = !state.colorsExact && exactAvailable;
          } else {
            state.colors = node.id;
            state.colorsExact = false;
          }
          for (const b of colorButtons) b.setAttribute("aria-pressed", String(b === btn));
          render();
        });
        colorButtons.push(btn);
        filterRow.append(btn);
        COLOR_TREE.filter((c) => c.parent === node.id && total(c.id) > 0)
          .sort((a, b) => (a.order ?? 99) - (b.order ?? 99) || total(b.id) - total(a.id))
          .forEach(build);
      };
      build(COLOR_NODE.all);
      // Algorithms start at the problem's initial palette if there are results for it (vertex coloring: exactly
      // Delta + 1), else at All; lower bounds always start at All.
      const initial = (COLOR_TREES[PROBLEM] || {}).initial;
      for (const bound of ["upper", "lower"]) {
        const use = bound === "upper" && initial && results.some((r) => r.bound === bound && colorNode(r) === initial.id);
        colorStart[bound] = use ? { colors: initial.id, colorsExact: Boolean(initial.exact) } : { colors: "all", colorsExact: false };
      }
      Object.assign(state, colorStart.upper);
      for (const b of colorButtons) {
        b.setAttribute("aria-pressed", String(b.querySelector(".pill-count").dataset.value === state.colors));
      }
      document.getElementById("colors-group").hidden = false;
    }

    // Graph classes: "All" (the default) or exactly one class. One option per class that occurs in this
    // problem's results, in vocabulary order; which of them are pressed or shown is decided in render().
    function classPills(container, occurring) {
      const values = Object.keys(GRAPH_CLASSES).filter((v) => occurring.has(v));
      for (const v of occurring) if (!values.includes(v)) values.push(v);
      const pick = (v) => { state.graphClass = v; render(); };
      const allBtn = el("button", { type: "button", class: "pill-all", "aria-pressed": "true" }, [
        "All", el("span", { class: "pill-count", "data-value": ALL_CLASSES }),
      ]);
      allBtn.addEventListener("click", () => pick("all"));
      container.append(allBtn);
      for (const v of values) {
        const btn = el("button", { type: "button", "aria-pressed": "false" }, [
          GRAPH_CLASSES[v] || humanize(v),
          el("span", { class: "pill-count", "data-value": v }),
        ]);
        btn.addEventListener("click", () => pick(v));
        container.append(btn);
      }
    }
    classPills(document.getElementById("class-filter"), new Set(results.map((r) => r.graph_class)));

    // Years: only results from the chosen range are shown and compared for the state of the art.
    // Years: one timeline per table, with the years that table has results in; each keeps its own range.
    // Only results from the chosen range are shown and compared for the state of the art.
    const yearRange = {};
    for (const bound of ["upper", "lower"]) {
      const years = [...new Set(results.filter((r) => r.bound === bound).map((r) => r.year))].sort((a, b) => a - b);
      if (years.length < 2) { timelines[bound] = null; continue; }
      const box = el("div", { class: "timeline" });
      const value = el("span");
      document.getElementById("timelines").append(box);
      const ctl = buildTimeline(box, value, years, (lo, hi) => {
        yearRange[bound] = { lo, hi };
        if (state.bound === bound) { state.yearLo = lo; state.yearHi = hi; render(); }
      });
      timelines[bound] = { box, value, ctl };
    }
    const useYearRange = () => {
      const range = yearRange[state.bound];
      state.yearLo = range ? range.lo : -Infinity;
      state.yearHi = range ? range.hi : Infinity;
    };

    for (const seg of section.querySelectorAll(".segmented[data-key]")) {
      seg.addEventListener("click", (e) => {
        const btn = e.target.closest("button");
        if (!btn) return;
        state[seg.dataset.key] = btn.dataset.value;
        for (const b of seg.querySelectorAll("button")) b.setAttribute("aria-pressed", String(b === btn));
        render();
      });
    }

    const savedChoice = { upper: { ...DEFAULTS.upper, ...colorStart.upper }, lower: { ...DEFAULTS.lower, ...colorStart.lower } };
    for (const tab of section.querySelectorAll(".bound-tabs [role=tab][data-bound]")) {
      // Each table keeps its own randomness, model and graph class choice.
      tab.addEventListener("click", () => {
        if (state.view !== "tables") showView("tables");
        if (tab.dataset.bound === state.bound) { render(); return; }
        savedChoice[state.bound] = { randomness: state.randomness, model: state.model, graphClass: state.graphClass,
                                     variant: state.variant, colors: state.colors, colorsExact: state.colorsExact };
        state.bound = tab.dataset.bound;
        useYearRange();
        for (const [key, value] of Object.entries(savedChoice[state.bound])) {
          state[key] = value;
          for (const b of section.querySelectorAll(`.segmented[data-key="${key}"] button`)) {
            b.setAttribute("aria-pressed", String(b.dataset.value === value));
          }
        }
        for (const b of section.querySelectorAll("#colors-filter button")) {
          b.setAttribute("aria-pressed", String(b.querySelector(".pill-count").dataset.value === state.colors));
        }
        render();
      });
    }

    document.getElementById("only-best").addEventListener("change", (e) => {
      state.onlyBest = e.target.checked;
      render();
    });

    document.getElementById("sort-year").addEventListener("click", () => {
      state.sort = state.sort === "year-desc" ? "year-asc" : "year-desc";
      render();
    });
    document.getElementById("sort-runtime").addEventListener("click", () => {
      state.sort = "runtime";
      render();
    });

    // A third tab with the chart of the state of the art over time, on pages that ask for it with
    // data-evolution="<regime id>" on the results section.
    const evolutionTab = document.getElementById("evolution-tab");
    const evolution = document.getElementById("evolution");
    function showView(view) {
      state.view = view;
      document.getElementById("tables-view").hidden = view !== "tables";
      document.getElementById("result-count").hidden = view !== "tables";
      evolution.hidden = view !== "evolution";
      evolutionTab.setAttribute("aria-selected", String(view === "evolution"));
    }
    let refreshEvolution = null;      // draws the chart for its current width (it is drawn once visible)
    if (section.dataset.evolution) {
      evolution.dataset.regime = section.dataset.evolution;
      refreshEvolution = drawEvolution(evolution);
    }
    evolutionTab.hidden = !refreshEvolution;
    evolutionTab.addEventListener("click", () => {
      closePopovers();
      showView("evolution");
      refreshEvolution();
      render();
    });

    render();

    // After saving a result the page reloads at #<result id>: widen the filters if they hide it, then show it.
    const wanted = location.hash && results.find((x) => x.id === decodeURIComponent(location.hash.slice(1)));
    if (wanted && !document.getElementById(wanted.id)) {
      const press = (seg, value) => {
        state[seg] = value;
        for (const b of section.querySelectorAll(`.segmented[data-key="${seg}"] button`)) {
          b.setAttribute("aria-pressed", String(b.dataset.value === value));
        }
      };
      state.bound = wanted.bound;
      press("randomness", wanted.bound === "lower" ? "deterministic" : wanted.randomness);
      if (timelines[state.bound]) timelines[state.bound].ctl.reset();
      useYearRange();
      press("model", wanted.bound === "lower" ? "CONGEST" : "LOCAL");   // the setting that lists them all
      if (hasDecomp) press("diameter", "all");
      if (hasVariant) press("variant", wanted.variant);
      if (hasColors) {
        state.colors = "all";
        state.colorsExact = false;
        for (const b of section.querySelectorAll("#colors-filter button")) {
          b.setAttribute("aria-pressed", String(b.querySelector(".pill-count").dataset.value === "all"));
        }
      }
      state.graphClass = "all";
      state.onlyBest = false;
      document.getElementById("only-best").checked = false;
      render();
    }
    const target = wanted && document.getElementById(wanted.id);
    if (target && target.closest("#results-body")) {
      target.classList.add("is-target");
      target.scrollIntoView({ block: "center" });
    }
  }

  // ---------- reductions ----------

  const INSTANCE_GRAPHS = {
    same: { name: "Input graph", latex: "G", short: null },
    "line-graph": { name: "Line graph", latex: "L(G)", short: "L(G)" },
    "clique-product": { name: "Product", latex: "G \\times K_{\\Delta+1}", short: "G × K" },
    components: { name: "Remaining components", latex: "C \\subseteq G", short: null },
    "split-vertices": { name: "Split vertices", latex: "G^{\\pm}", short: null },
    square: { name: "Square graph", latex: "G^{2}", short: "G²" },
  };

  function reductionName(r) {
    return `${problemInfo(r.from.problem).name} → ${problemInfo(r.to.problem).name}`;
  }

  // Diagram: the four symmetry-breaking problems in the corners, network decomposition in the middle, and
  // sinkless orientation with the problems it reduces to (edge coloring, degree splitting) in a row below, and
  // the LLL below them, in the middle so that its arrow to network decomposition passes between the boxes.
  const MAP_NODES = {
    "maximal-matching": [110, 50], mis: [470, 50],
    "edge-coloring": [110, 290], "vertex-coloring": [470, 290],
    "network-decomposition": [290, 170],
    "sinkless-orientation": [110, 400], "degree-splitting": [490, 400],
    lll: [270, 500],
  };
  const SVG_NS = "http://www.w3.org/2000/svg";

  function svg(tag, attrs, children) {
    const node = document.createElementNS(SVG_NS, tag);
    for (const [k, v] of Object.entries(attrs || {})) {
      if (k === "text") node.textContent = v;
      else node.setAttribute(k, v);
    }
    for (const c of children || []) node.append(c);
    return node;
  }

  function drawReductionMap(root, reductions) {
    const size = {};
    const nodes = svg("g", { class: "map-nodes" });
    for (const [id, [x, y]] of Object.entries(MAP_NODES)) {
      const p = problemInfo(id);
      const w = p.name.length * 9.2 + 30, h = 42;
      size[id] = [w, h];
      const box = svg("g", { class: "map-node" }, [
        svg("rect", { x: x - w / 2, y: y - h / 2, width: w, height: h, rx: 8 }),
        svg("text", { x, y: y + 6, "text-anchor": "middle", text: p.name }),
      ]);
      nodes.append(p.page ? svg("a", { href: p.page }, [box]) : box);
    }

    // One arrow per (from, to) pair; arrows in both directions are drawn side by side.
    const pairs = new Map();
    for (const r of reductions) {
      const key = `${r.from.problem}>${r.to.problem}`;
      if (!pairs.has(key)) pairs.set(key, []);
      pairs.get(key).push(r);
    }
    const arrows = svg("g", { class: "map-arrows" });
    for (const [key, list] of pairs) {
      const [from, to] = key.split(">");
      if (!MAP_NODES[from] || !MAP_NODES[to]) continue;
      if (from === to) {
        // Reduction within one problem (e.g. shattering): a loop on the outer side of the box (left for boxes
        // on the left half of the map, right for the others), away from the arrows between problems.
        const [x, y] = MAP_NODES[from], [w, h] = size[from];
        const side = x < 290 ? -1 : 1;
        const sx = x + side * (w / 2 - 8), sy = y + h / 2 + 2, ex = x + side * (w / 2 + 2), ey = y + h / 2 - 12;
        const d = `M${sx},${sy} C${sx + side * 4},${sy + 46} ${ex + side * 40},${ey + 30} ${ex + side * 4},${ey}`;
        arrows.append(svg("a", { href: `#${list[0].id}`, class: "map-arrow", "data-from": from, "data-to": to }, [
          svg("title", { text: list.map((r) => `${reductionName(r)}: ${r.title}`).join("\n") }),
          svg("path", { d, class: "hit", fill: "none" }),
          svg("path", { d, class: "shaft", fill: "none", "marker-end": "url(#map-head)" }),
        ]));
        continue;
      }
      const [x1, y1] = MAP_NODES[from], [x2, y2] = MAP_NODES[to];
      const len = Math.hypot(x2 - x1, y2 - y1), dx = (x2 - x1) / len, dy = (y2 - y1) / len;
      const nx = -dy, ny = dx;                                   // left-hand normal
      const shift = pairs.has(`${to}>${from}`) ? 9 : 0;
      // Distance from a box centre to its border along the arrow.
      const exit = ([w, h]) => Math.min(w / 2 / Math.abs(dx || 1e-9), h / 2 / Math.abs(dy || 1e-9));
      const a = exit(size[from]) + 4, b = exit(size[to]) + 8;
      const sx = x1 + dx * a + nx * shift, sy = y1 + dy * a + ny * shift;
      const ex = x2 - dx * b + nx * shift, ey = y2 - dy * b + ny * shift;
      const title = list.map((r) => `${reductionName(r)}: ${r.title}`).join("\n");
      const group = svg("a", { href: `#${list[0].id}`, class: "map-arrow", "data-from": from, "data-to": to }, [
        svg("title", { text: title }),
        svg("line", { x1: sx, y1: sy, x2: ex, y2: ey, class: "hit" }),
        svg("line", { x1: sx, y1: sy, x2: ex, y2: ey, class: "shaft", "marker-end": "url(#map-head)" }),
      ]);
      const label = INSTANCE_GRAPHS[list[0].instance.graph];
      if (label && label.short) {
        const off = shift + 16;
        const lx = (sx + ex) / 2 + nx * off, ly = (sy + ey) / 2 + ny * off;
        const anchor = Math.abs(nx) < 0.3 ? "middle" : nx > 0 ? "start" : "end";
        const text = svg("text", { x: lx, y: ly + 5, "text-anchor": anchor, class: "map-label" }, [label.short]);
        if (list[0].instance.graph === "clique-product") {
          text.append(svg("tspan", { "baseline-shift": "sub", "font-size": "0.75em", text: "Δ+1" }));
        }
        group.append(text);
      }
      arrows.append(group);
    }
    root.replaceChildren(
      svg("defs", {}, [svg("marker", {
        id: "map-head", viewBox: "0 0 10 10", refX: "8", refY: "5",
        markerWidth: "7", markerHeight: "7", orient: "auto-start-reverse",
      }, [svg("path", { d: "M0,0 L10,5 L0,10 z" })])]),
      arrows, nodes);
  }

  function setupReductions() {
    const reductions = data.reductions || [];

    function problemCell(p) {
      const cell = el("td", { class: "col-problem" }, [problemLink(p.problem)]);
      if (p.colors) cell.append(el("span", { class: "sub" }, [tex(`${p.colors.latex} \\text{ colors}`)]));
      if (p.criterion) cell.append(el("span", { class: "sub" }, [tex(p.criterion.latex), ` (${p.criterion.class})`]));
      return cell;
    }

    function instanceCell(r) {
      const g = INSTANCE_GRAPHS[r.instance.graph] || { name: humanize(r.instance.graph), latex: "" };
      const cell = el("td", { class: "col-instance" }, [
        el("span", {}, [`${g.name} `, tex(g.latex)]),
      ]);
      if (r.instance.graph !== "same") {
        cell.append(
          el("span", { class: "sub" }, [tex(`n' = ${r.instance.n.latex}`)]),
          el("span", { class: "sub" }, [tex(`\\Delta' = ${r.instance.Delta.latex}`)]),
        );
      }
      if (r.graph_class) {
        cell.append(el("span", { class: "sub", text: `Only on ${(GRAPH_CLASSES[r.graph_class] || humanize(r.graph_class)).toLowerCase()}` }));
      }
      for (const a of r.assumptions || []) {
        cell.append(el("span", { class: "sub", text: `Needs: ${ASSUMPTIONS[a] || humanize(a)}` }));
      }
      return cell;
    }

    const rows = reductions.map((r) => {
      // As in the result tables: the review status (only while editing), and Edit or Report an issue.
      const status = r.status || "approved";
      const statusChip = el("span", { class: `chip status-chip status-${status}`, title: `Status: ${status}`,
                                      text: humanize(status) });
      const editBtn = el("button", { type: "button", class: "bib-edit-btn entry-edit", "aria-expanded": "false",
                                     title: "Edit this reduction", text: "Edit" });
      const reportBtn = el("button", { type: "button", class: "bib-edit-btn entry-report", "aria-expanded": "false",
                                       title: "Report an issue with this reduction", text: "Report an issue" });
      const tr = el("tr", { id: r.id, class: `status-${status}` }, [
        problemCell(r.from),
        el("td", { class: "col-with" }, [tex("T")]),
        problemCell(r.to),
        el("td", { class: "col-runtime" }, [runtimeTex(r.runtime.latex)]),
        instanceCell(r),
        el("td", { class: "col-model" }, [
          ...modelChips(r.models),
          ...randomnessChips(r.randomness),
        ]),
        sourceCell(r.sources),
        el("td", { class: "col-technique" }, [
          el("span", { class: "technique", text: r.title }),
          ...(r.comments ? [el("span", { class: "sub" }, commentNodes(r.comments))] : []),
        ]),
        el("td", { class: "col-edit" }, [el("div", { class: "edit-stack" }, [statusChip, editBtn, reportBtn])]),
      ]);
      editBtn.addEventListener("click", () => toggleReductionForm(r, tr, editBtn));
      reportBtn.addEventListener("click", () => toggleReductionReport(r, tr, reportBtn));
      return tr;
    });
    document.getElementById("reductions-body").replaceChildren(...rows);
    const map = document.getElementById("reduction-map");
    // Rejected reductions (only bundled for review, see build_site.py) are listed but not drawn.
    drawReductionMap(map, reductions.filter((r) => r.status !== "rejected"));
    renderMath(document.querySelector(".illustration figcaption"));

    // Problem filter: show the reductions from or to one problem (single choice).
    let selected = "all";
    const involves = (r, p) => p === "all" || r.from.problem === p || r.to.problem === p;
    const filter = document.getElementById("reduction-filter");
    const occurring = new Set(reductions.flatMap((r) => [r.from.problem, r.to.problem]));
    const options = ["all", ...Object.keys(PROBLEMS).filter((p) => occurring.has(p)),
      ...[...occurring].filter((p) => !PROBLEMS[p])];
    const buttons = options.map((p) => {
      const n = reductions.filter((r) => involves(r, p)).length;
      const btn = el("button", { type: "button", "aria-pressed": String(p === selected) }, [
        p === "all" ? "All" : problemInfo(p).name,
        el("span", { class: "pill-count", text: String(n) }),
      ]);
      btn.addEventListener("click", () => { selected = p; render(); });
      filter.append(btn);
      return btn;
    });

    function render() {
      buttons.forEach((b, i) => b.setAttribute("aria-pressed", String(options[i] === selected)));
      let shown = 0;
      reductions.forEach((r, i) => {
        const on = involves(r, selected);
        rows[i].hidden = !on;
        const form = rows[i].nextElementSibling;   // an open edit or report form goes with its row
        if (form && form.classList.contains("edit-row")) form.hidden = !on;
        if (on) shown += 1;
      });
      for (const a of map.querySelectorAll(".map-arrow")) {
        a.classList.toggle("is-dim", selected !== "all" && a.dataset.from !== selected && a.dataset.to !== selected);
      }
      const total = reductions.length;
      document.getElementById("reduction-count").textContent = shown === total
        ? (total === 1 ? "1 reduction" : `${total} reductions`)
        : `${shown} of ${total} reductions`;
    }
    render();
  }

  // ---------- bibliography ----------

  function joinAuthors(names) {
    if (names.length <= 2) return names.join(" and ");
    return `${names.slice(0, -1).join(", ")} and ${names[names.length - 1]}`;
  }

  function setupBibliography() {
    const byPaper = new Map();
    const add = (entry, sources, key) => {
      for (const s of sources || []) {
        if (!s.paper) continue;   // sources that are not papers are not in the bibliography
        if (!byPaper.has(s.paper)) byPaper.set(s.paper, []);
        byPaper.get(s.paper).push({ [key]: entry, reference: s.reference });
      }
    };
    for (const r of data.results) add(r, r.sources, "result");
    for (const r of data.reductions || []) add(r, r.sources, "reduction");
    const papers = [...byPaper.keys()].map((id) => data.papers[id]).filter(Boolean)
      .sort((a, b) => a.sort_key.localeCompare(b.sort_key));

    // Readable names for the hosts that public_url links usually point to.
    const HOSTS = {
      "arxiv.org": "arXiv", "dl.acm.org": "ACM DL", "ieeexplore.ieee.org": "IEEE Xplore",
      "www.sciencedirect.com": "ScienceDirect", "link.springer.com": "Springer",
      "epubs.siam.org": "SIAM", "drops.dagstuhl.de": "LIPIcs", "doi.org": "DOI",
    };

    // Name of the link to the public version: the publisher or archive, else "PDF" for other PDFs.
    function publicLinkText(url) {
      try {
        const u = new URL(url);
        return HOSTS[u.hostname] || (/\.pdf$/i.test(u.pathname) ? "PDF" : u.hostname);
      } catch (e) {
        return "Paper";
      }
    }

    // The versions (venue and year, as plain text), followed by the one link to the public version.
    function versionLine(paper) {
      const line = el("p", { class: "bib-venues" });
      paper.versions.forEach((v, i) => {
        if (i > 0) line.append(document.createTextNode(" · "));
        line.append(el("span", { title: v.venue_name, text: `${v.venue} ${v.year}` }));
        if (v.title) line.append(el("span", { class: "bib-alt-title", text: ` (as “${v.title}”)` }));
      });
      if (paper.public_url) {
        line.append(document.createTextNode(" · "),
          el("a", { class: "bib-public", href: paper.public_url, target: "_blank", rel: "noopener",
                    text: `${publicLinkText(paper.public_url)} ↗` }));
      }
      // Further links (e.g. the conference a paper was submitted to), under their own name.
      for (const link of paper.links || []) {
        line.append(document.createTextNode(" · "),
          el("a", { class: "bib-public", href: link.url, target: "_blank", rel: "noopener", text: `${link.name} ↗` }));
      }
      return line;
    }

    function reductionItem({ reduction: r, reference }) {
      return el("li", { class: "bib-result" }, [
        el("span", { class: "bib-result-kind", text: "Reduction" }),
        el("span", { class: "bib-result-problem" }, [
          el("a", { href: `reductions.html#${r.id}`, text: reductionName(r) }),
        ]),
        el("span", { class: "bib-result-runtime" }, [tex(r.runtime.latex)]),
        el("span", { class: "bib-result-model" }, modelChips(r.models)),
        el("span", { class: "bib-result-meta", text: [r.title, reference].filter(Boolean).join(" · ") }),
      ]);
    }

    function resultItem({ result: r, reference }) {
      const name = problemLink(r.problem);
      const classText = GRAPH_CLASSES[r.graph_class] || humanize(r.graph_class);
      const extras = [classText, ...(r.assumptions || []).map((a) => ASSUMPTIONS[a] || humanize(a)), reference]
        .filter(Boolean).join(" · ");
      return el("li", { class: "bib-result" }, [
        el("span", { class: "bib-result-kind", text: r.bound === "lower" ? "Lower bound for" : "Algorithm for" }),
        el("span", { class: "bib-result-problem" }, [name]),
        el("span", { class: "bib-result-runtime" }, [tex(r.runtime.latex)]),
        el("span", { class: "bib-result-model" }, [
          ...randomnessChips(r.randomness),
          modelChip(r.model),
        ]),
        el("span", { class: "bib-result-meta", text: extras }),
      ]);
    }

    // ---------- editing a paper ----------
    // With scripts/serve.py the form saves to data/papers/<id>.yaml; otherwise it shows the YAML to copy.

    const authorChoices = Object.entries(data.authors || {}).sort((a, b) => a[1].localeCompare(b[1]));
    const venueChoices = (type) => Object.entries(data.venues || {})
      .filter(([, v]) => !type || v.type === type)
      .map(([id, v]) => [id, v.short_name ? `${v.short_name} (${v.name})` : v.name])
      .sort((a, b) => a[1].localeCompare(b[1]));

    function authorRow(id) {
      const row = el("div", { class: "bib-row bib-author-row" });
      row.append(el("select", { "aria-label": "Author" }, options(authorChoices, id)), removeButton(row));
      return row;
    }
    function versionRow(v) {
      const row = el("div", { class: "bib-row bib-version-row" });
      const type = el("select", { "data-k": "type", "aria-label": "Type" },
        options([["conference", "Conference"], ["journal", "Journal"], ["preprint", "Preprint"], ["book", "Book"]], v.type || "conference"));
      const venue = el("select", { "data-k": "venue", "aria-label": "Venue" });
      const fillVenues = () => venue.replaceChildren(...options(venueChoices(type.value), v.venue));
      type.addEventListener("change", () => { v.venue = venue.value; fillVenues(); });
      fillVenues();
      const input = (k, label, attrs) => el("input", { "data-k": k, "aria-label": label, placeholder: label,
                                                      value: v[k] ?? "", ...attrs });
      row.append(type, venue, input("year", "Year", { type: "number", min: "1900", max: "2100", class: "bib-year" }),
        input("title", "Title if different"), input("doi", "DOI"), input("arxiv", "arXiv id"), input("url", "URL"),
        removeButton(row));
      return row;
    }

    function toggleEditForm(paper, body, btn) {
      const open = body.querySelector(".bib-form");
      if (open) { open.remove(); btn.setAttribute("aria-expanded", "false"); return; }
      btn.setAttribute("aria-expanded", "true");
      const raw = paper.raw || {};
      const text = (name, value, attrs) => el("input", { name, value: value ?? "", ...attrs });
      const label = text("label", raw.label), title = text("title", raw.title);
      const url = text("public_url", raw.public_url, { type: "url", placeholder: "https://…" });
      const authors = el("div", { class: "bib-rows" }, (raw.authors || []).map(authorRow));
      const versions = el("div", { class: "bib-rows" }, (raw.versions || []).map((v) => versionRow({ ...v })));
      const addAuthor = el("button", { type: "button", class: "bib-add", text: "+ Author" });
      addAuthor.addEventListener("click", () => authors.append(authorRow(authorChoices[0][0])));
      const addVersion = el("button", { type: "button", class: "bib-add", text: "+ Version" });
      addVersion.addEventListener("click", () => versions.append(versionRow({ type: "conference" })));
      const status = el("p", { class: "bib-status", "aria-live": "polite" });
      const yamlBox = el("pre", { class: "bib-yaml", hidden: "" });
      const save = el("button", { type: "submit", class: "bib-save", text: editable ? "Save" : "Show YAML" });
      const cancel = el("button", { type: "button", class: "bib-cancel", text: "Cancel" });
      cancel.addEventListener("click", () => { form.remove(); btn.setAttribute("aria-expanded", "false"); });

      const form = el("form", { class: "bib-form" }, [
        el("div", { class: "bib-grid" }, [field("Label", label), field("Title", title), field("Public URL", url)]),
        el("fieldset", {}, [el("legend", { text: "Authors" }), authors, addAuthor]),
        el("fieldset", {}, [el("legend", { text: "Versions" }), versions, addVersion]),
        el("div", { class: "bib-actions" }, [save, cancel, status]),
        yamlBox,
      ]);
      form.addEventListener("submit", async (e) => {
        e.preventDefault();
        const out = {
          id: paper.id, label: label.value.trim(), title: title.value.trim(),
          authors: [...authors.querySelectorAll("select")].map((s) => s.value),
        };
        if (url.value.trim()) out.public_url = url.value.trim();
        if (raw.links && raw.links.length) out.links = raw.links;   // not editable in the form, kept as they are
        out.versions = [...versions.querySelectorAll(".bib-version-row")].map((row) => {
          const v = {};
          for (const inp of row.querySelectorAll("[data-k]")) {
            const val = inp.value.trim();
            if (val) v[inp.dataset.k] = inp.dataset.k === "year" ? Number(val) : val;
          }
          return v;
        });
        await saveEntry("papers", paper.id, out, status, yamlBox, paper.id);
      });
      body.append(form);
      label.focus();
    }

    // Open (or close) the report form for a paper below its entry.
    function togglePaperReport(paper, body, btn) {
      const open = body.querySelector(".bib-form");
      if (open) { open.remove(); btn.setAttribute("aria-expanded", "false"); return; }
      btn.setAttribute("aria-expanded", "true");
      const venues = paper.versions.map((v) => `${v.venue} ${v.year}`).join(" · ");
      const info = {
        kind: "papers", id: paper.id, kindName: "Paper", what: "this paper's entry", yaml: toYaml(paper.raw || {}),
        title: `${paper.label}: ${paper.title}`,
        details: [
          `**Authors:** ${joinAuthors(paper.authors)}`,
          ...(venues ? [`**Versions:** ${venues}`] : []),
          ...(paper.public_url ? [`**Link:** ${paper.public_url}`] : []),
          ...(paper.links || []).map((l) => `**${l.name}:** ${l.url}`),
        ],
      };
      const { form, focus } = reportForm(info, () => { form.remove(); btn.setAttribute("aria-expanded", "false"); btn.focus(); });
      body.append(form);
      focus();
    }

    // ---------- search ----------
    // A paper matches if every word of the query occurs in its title (any version's), its label, an author's
    // name or the name of a problem it has a result for (a reduction counts for the problem it solves).
    // Case and accents are ignored. A word that is a one-word problem name ("MIS") matches only that problem,
    // not titles or names that contain it (Misra).
    const PROBLEM_ALIASES = { mis: ["maximal independent set"] };
    const normalize = (s) => s.normalize("NFD").replace(/[̀-ͯ]/g, "").toLowerCase()
      .replace(/[^a-z0-9]+/g, " ").trim();
    const problemWords = new Map(Object.keys(PROBLEMS).map((id) => [normalize(PROBLEMS[id].name), id])
      .filter(([name]) => !name.includes(" ")));
    const searchable = [];   // {li, details, problems: Set of problem ids, text: normalized title/label/authors/problems}

    const list = document.getElementById("bib-list");
    for (const paper of papers) {
      const entries = byPaper.get(paper.id);
      const results = entries.filter((e) => e.result)
        .sort((a, b) => a.result.problem.localeCompare(b.result.problem) || a.result.year - b.result.year);
      const reductions = entries.filter((e) => e.reduction);
      const count = (k, word) => (k === 0 ? null : k === 1 ? `1 ${word}` : `${k} ${word}s`);
      const titleNode = paper.public_url
        ? el("a", { href: paper.public_url, target: "_blank", rel: "noopener", text: paper.title })
        : el("span", { text: paper.title });
      const details = el("details", { class: "bib-results" }, [
        el("summary", {}, [
          el("span", { text: [count(results.length, "result"), count(reductions.length, "reduction")]
            .filter(Boolean).join(" · ") }),
          el("span", { class: "chevron", "aria-hidden": "true" }),
        ]),
        el("ul", {}, [...results.map(resultItem), ...reductions.map(reductionItem)]),
      ]);
      const body = el("div", { class: "bib-body" }, [
        el("p", { class: "bib-authors", text: joinAuthors(paper.authors) }),
        el("p", { class: "bib-title" }, [titleNode]),
        versionLine(paper),
        details,
      ]);
      const editBtn = el("button", { type: "button", class: "bib-edit-btn entry-edit", "aria-expanded": "false",
                                     title: "Edit this paper's entry", text: "Edit" });
      editBtn.addEventListener("click", () => toggleEditForm(paper, body, editBtn));
      const reportBtn = el("button", { type: "button", class: "bib-edit-btn entry-report", "aria-expanded": "false",
                                       title: "Report an issue with this paper's entry", text: "Report an issue" });
      reportBtn.addEventListener("click", () => togglePaperReport(paper, body, reportBtn));
      const li = el("li", { class: "bib-entry", id: paper.id }, [
        el("div", { class: "bib-side" }, [el("span", { class: "bib-label", text: paper.label }), editBtn, reportBtn]),
        body,
      ]);
      list.append(li);

      const problems = new Set([...results.map((e) => e.result.problem), ...reductions.map((e) => e.reduction.from.problem)]);
      const text = [
        paper.title, paper.label, ...paper.versions.map((v) => v.title || ""), ...paper.authors,
        ...[...problems].flatMap((id) => [problemInfo(id).name, ...(PROBLEM_ALIASES[id] || [])]),
      ].map(normalize).join(" ");
      searchable.push({ li, details, problems, text: ` ${text} ` });
    }

    document.getElementById("bib-count").textContent =
      `${papers.length} papers with at least one result or reduction in the database, sorted by first author.`;

    const search = document.getElementById("bib-search");
    const searchStatus = document.getElementById("bib-search-status");
    const matches = (item, words) => words.every((w) =>
      problemWords.has(w) ? item.problems.has(problemWords.get(w)) : item.text.includes(w));
    function applySearch() {
      const words = normalize(search.value).split(" ").filter(Boolean);
      let shown = 0;
      for (const item of searchable) {
        const hit = matches(item, words);
        item.li.hidden = !hit;
        if (hit) shown++;
      }
      const q = search.value.trim();
      searchStatus.textContent = !words.length ? ""
        : shown === 0 ? `No papers match “${q}”.`
        : `${shown} of ${papers.length} papers match “${q}”.`;
      // Keep the query in the address (as ?q=…) so that a search can be linked to.
      const url = new URL(location.href);
      if (q) url.searchParams.set("q", q); else url.searchParams.delete("q");
      history.replaceState(history.state, "", url);
      syncToggle();
    }
    search.addEventListener("input", applySearch);

    const toggle = document.getElementById("toggle-all");
    // Expand all / Collapse all act on the papers the search shows.
    const panels = () => searchable.filter((s) => !s.li.hidden).map((s) => s.details);
    const syncToggle = () => {
      const visible = panels();
      const allOpen = visible.length > 0 && visible.every((d) => d.open);
      toggle.textContent = allOpen ? "Collapse all" : "Expand all";
      toggle.setAttribute("aria-pressed", String(allOpen));
      toggle.disabled = visible.length === 0;
    };
    toggle.addEventListener("click", () => {
      const open = !panels().every((d) => d.open);
      for (const d of panels()) d.open = open;
      syncToggle();
    });
    list.addEventListener("toggle", syncToggle, true);

    const initialQuery = new URLSearchParams(location.search).get("q");
    if (initialQuery) { search.value = initialQuery; applySearch(); }

    // A link to bibliography.html#paper-id opens that paper's panel.
    const target = location.hash && document.getElementById(decodeURIComponent(location.hash.slice(1)));
    if (target) {
      const d = target.querySelector("details");
      if (d) d.open = true;
      target.classList.add("is-target");
      target.scrollIntoView();
    }
  }

  // ---------- model overviews (LOCAL and CONGEST) ----------

  // One row per problem, with its parameters: a palette (color tree node) for colorings, the variant and
  // discrepancy for degree splitting, a filter on the decomposition for network decomposition.
  const OVERVIEW_ROWS = [
    { id: "mm", problem: "maximal-matching", name: "Maximal matching" },
    { id: "mis", problem: "mis", name: "MIS" },
    { id: "vc-delta1", problem: "vertex-coloring", palette: "delta1", name: "(Δ+1)-vertex coloring" },
    { id: "vc-delta", problem: "vertex-coloring", palette: "delta", name: "Δ-vertex coloring",
      note: "Δ ≥ 3, no (Δ+1)-clique" },
    { id: "ec-two1", problem: "edge-coloring", palette: "two1", name: "(2Δ−1)-edge coloring" },
    { id: "ec-delta1", problem: "edge-coloring", palette: "delta1", name: "(Δ+1)-edge coloring" },
    { id: "nd", problem: "network-decomposition", name: "Network decomposition",
      note: "O(log n) colors, cluster diameter O(log n)",
      // Decompositions with at most O(log n) colors and diameter (weak or strong).
      filter: (r) => {
        const atConst = A.REGIMES.find((g) => g.id === "const");
        const limit = A.simplify("log(n)", atConst).term;
        return ["colors", "diameter"].every((k) => {
          const s = A.simplify(r.decomposition[k].expr, atConst);
          return !s.error && A.compare(s.term, limit) <= 0;
        });
      } },
    { id: "ds", problem: "degree-splitting", name: "Degree splitting", variant: "directed",
      discrepancy: "eps*Delta", note: "directed, discrepancy εΔ for a constant ε > 0" },
    { id: "so", problem: "sinkless-orientation", name: "Sinkless orientation", note: "minimum degree Δ ≥ 3" },
    { id: "lll", problem: "lll", palette: "polynomial", name: "Lovász Local Lemma",
      note: "polynomial criterion, Δ = dependency degree d" },
  ];

  // The regimes of Delta offered in the overview; "worst" takes, for every bound, the worst case over all sampled Delta.
  const OVERVIEW_REGIMES = [
    { id: "worst", latex: "\\text{any } \\Delta", title: "Worst case over Δ",
      text: "Each bound as a function of n alone: the worst case over all Δ up to n." },
    { id: "const", latex: "\\Delta = \\Theta(1)", title: "Constant degree", text: "Bounded-degree graphs." },
    { id: "loglog", latex: "\\Delta = \\Theta(\\log\\log n)", title: "Very small degree",
      text: "log Δ = Θ(log log log n): factors polynomial in Δ are polylog log n." },
    { id: "log", latex: "\\Delta = \\Theta(\\log n)", title: "Logarithmic degree",
      text: "The threshold where O(Δ) algorithms meet polylog n ones." },
    { id: "exp12", latex: "\\Delta = 2^{\\Theta(\\sqrt{\\log n})}", title: "Quasi-polylogarithmic degree",
      text: "log Δ = Θ(√log n): where bounds in log Δ and in log n trade off." },
    { id: "n", latex: "\\Delta = \\Theta(n)", title: "Polynomial degree",
      text: "Dense graphs, log Δ = Θ(log n)." },
  ];

  const GAP_CLASSES = {
    tight: { label: "Tight", text: "upper and lower bound match asymptotically" },
    almost: { label: "Almost tight", text: "the bounds match up to a factor polylogarithmic in the lower bound" },
    poly: { label: "Polynomial gap", text: "the upper bound is polynomial in the lower bound" },
    exp: { label: "Exponential gap", text: "the upper bound is exponential in the lower bound, or more" },
    none: { label: "No lower bound", text: "no nontrivial lower bound is known" },
  };

  // Per model: the trivial upper bound and how it is achieved, and what the model allows.
  const MODELS = {
    LOCAL: { trivial: "n", trivialText: "Every node can learn the whole graph in O(n) rounds",
      text: "messages of unbounded size" },
    // A leader collects the m <= n Delta / 2 edges over a BFS tree, pipelined in O(m + D) rounds, and sends the
    // nodes their outputs back.
    CONGEST: { trivial: "n * Delta", trivialText: "A leader can collect all m = O(nΔ) edges over a BFS tree, "
      + "solve the problem and send the outputs back in O(nΔ) rounds", text: "messages of O(log n) bits" },
  };

  function setupOverview(model) {
    const root = document.getElementById("overview");
    const MODEL = MODELS[model];
    if (!root) return;
    const CONST = A.REGIMES.find((g) => g.id === "const");
    const ONE = A.simplify("O(1)", CONST);
    const TRIVIAL = ONE.term;

    const usable = (s) => s && !s.error && !s.na;

    // Runtime of result r at regime g, as {term, latex} | {error} | {na} (it does not apply for this Delta).
    const cache = new Map();
    function at(r, g) {
      const key = `${r.id}|${g.id}`;
      if (!cache.has(key)) {
        const allowed = allowedRegimes(r);
        cache.set(key, allowed && !allowed.includes(g.id) ? { na: true } : A.simplify(r.runtime.expr, g));
      }
      return cache.get(key);
    }

    // Assumptions on Delta that algorithms may rely on in regime g.
    function regimeAssumptions(g) {
      const list = Object.keys(ASSUMPTION_REGIMES).filter((a) => ASSUMPTION_REGIMES[a].includes(g.id));
      // A growing Delta exceeds any constant, so also Delta >= Delta_0 and, for a constant eps, eps > 1/Delta.
      if (g.id !== "const") list.push("max-degree-constant", "eps-greater-inverse-delta");
      return list;
    }

    // The results of a row that count for a bound and randomness in the model at regime g (see computeSeries on the
    // problem pages): algorithms for general graphs (for constant Delta also bounded-degree graphs) under
    // assumptions the regime satisfies, lower bounds for any class whose assumptions only restrict Delta or give
    // extra input.
    function pool(row, bound, randomness, g) {
      const palette = row.palette ? colorNodeMap(row.problem)[row.palette] : null;
      const target = {
        problem: row.problem, bound, model, randomness,
        graph_class: bound === "upper" && g.id === "const" ? "bounded-degree" : "general",
        assumptions: bound === "upper" ? regimeAssumptions(g) : [],
        variant: row.variant, discrepancy: row.discrepancy ? { expr: row.discrepancy } : undefined,
      };
      const lowerOk = (a) => ASSUMPTION_REGIMES[a] || a.startsWith("given-");
      return data.results.filter((s) => s.problem === row.problem && s.status !== "rejected"
        && appliesTo(s, palette ? { ...target, colors: s.colors } : target)
        && paletteFitsOf(row.problem, s, palette)
        && (bound === "upper" || (s.assumptions || []).every(lowerOk))
        && (!row.filter || row.filter(s)));
    }

    // Results obtained directly come before those obtained by a reduction, then the earliest first.
    const order = (a, b) => Boolean(a.reduce_to) - Boolean(b.reduce_to) || a.year - b.year || a.id.localeCompare(b.id);

    // The best bound at regime g: {term, latex, results, regime} or null (no algorithm / no nontrivial lower bound).
    function bestAt(row, bound, randomness, g) {
      const lower = bound === "lower";
      const regimes = lower && LOWER_BOUNDS_CARRY_UP.has(row.problem) ? A.REGIMES.slice(0, A.REGIMES.indexOf(g) + 1) : [g];
      let best = null;
      for (const r of pool(row, bound, randomness, g)) {
        // A lower bound counts at its strongest regime up to g (if it carries over to larger Delta).
        let v = null;
        for (const h of regimes) {
          const s = at(r, h);
          if (usable(s) && (!lower || A.compare(s.term, TRIVIAL) > 0) && (!v || A.compare(s.term, v.term) > 0)) v = s;
        }
        if (!v) continue;
        // Every algorithm takes at least a constant number of rounds (e.g. O(log_Delta log n) for large Delta).
        if (!lower && A.compare(v.term, TRIVIAL) < 0) v = ONE;
        const c = best ? A.compare(v.term, best.term) : 0;
        if (!best || c === (lower ? 1 : -1)) best = { term: v.term, latex: v.latex, results: [r], regime: g };
        else if (c === 0) best.results.push(r);
      }
      // Gathering the whole graph solves every problem (in O(n) rounds in LOCAL, O(n Delta) in CONGEST), so no
      // upper bound is worse than that.
      const trivial = lower ? null : A.simplify(MODEL.trivial, g);
      if (trivial && (!best || A.compare(best.term, trivial.term) > 0)) {
        best = { term: trivial.term, latex: trivial.latex, results: [], trivial: true, regime: g };
      }
      if (best) best.results.sort(order);
      return best;
    }

    // The best bound for a regime choice; for "worst", the worst case over all sampled Delta.
    function bound(row, which, randomness, regimeId) {
      if (regimeId !== "worst") return bestAt(row, which, randomness, A.REGIMES.find((g) => g.id === regimeId));
      let worst = null;
      for (const g of A.REGIMES) {
        const b = bestAt(row, which, randomness, g);
        if (!b) continue;
        // The worst case for an algorithm is its slowest regime; for a lower bound its strongest.
        if (!worst || A.compare(b.term, worst.term) > 0) worst = b;
      }
      return worst;
    }

    function classOf(lb, ub) {
      if (!lb) return "none";
      return A.classify(lb.term, ub.term);
    }

    // ---------- rendering ----------

    const state = { regime: "worst" };
    const fromHash = new URLSearchParams(location.hash.slice(1)).get("delta");
    if (OVERVIEW_REGIMES.some((o) => o.id === fromHash)) state.regime = fromHash;

    // A compact marker for a result obtained by a reduction, linking to the reduction. It names the problem the
    // result comes from (e.g. "via sinkless orientation" for a degree splitting lower bound, "via MIS" for a
    // matching algorithm), or for a reduction within the problem the technique (e.g. "via shattering").
    function reductionMark(r) {
      const target = data.results.find((x) => x.id === r.reduce_to);
      if (!target) return null;
      const used = reductionFor(r, target);
      const p = problemInfo(target.problem);
      const sameProblem = target.problem === r.problem;
      // A palette with a fixed number of colors names the coloring, e.g. the 3-coloring of cycles.
      let name = target.colors && /^\d+$/.test(target.colors.latex) ? `${target.colors.latex}-coloring` : p.name;
      if (name !== name.toUpperCase()) name = name.charAt(0).toLowerCase() + name.slice(1);   // keep "MIS"
      const label = (target.sources && sourceLabel(target.sources[0])) || target.title;
      const title = `Obtained by a reduction${used ? ` (${used.title.toLowerCase()})` : ""} from `
        + `${sameProblem ? "" : `${p.name}: `}${target.title} (${label})`;
      const text = `via ${sameProblem ? (used ? used.title.toLowerCase() : "reduction") : name}`;
      return used
        ? el("a", { class: "chip via", href: `reductions.html#${used.id}`, title, text })
        : el("span", { class: "chip via", title, text });
    }

    // The result a bound comes from: its source, linking to the result on its problem page.
    function resultLink(r) {
      const page = problemInfo(r.problem).page;
      const label = (r.sources && sourceLabel(r.sources[0])) || r.title;
      return page ? el("a", { href: `${page}#${r.id}`, title: r.title, text: label }) : el("span", { text: label });
    }

    function boundCell(b, which) {
      const cell = el("td", { class: `col-${which}` });
      if (!b) {
        cell.append(el("span", { class: "muted", text: "—" }));
        return cell;
      }
      cell.append(runtimeTex(b.latex));
      const meta = el("div", { class: "ov-source" });
      if (b.trivial) {
        meta.append(el("span", { class: "muted", title: MODEL.trivialText, text: "trivial" }));
      } else {
        const [first, ...rest] = b.results;
        meta.append(resultLink(first));
        if (first.reduce_to) meta.append(" ", reductionMark(first));
        if (rest.length) {
          meta.append(" ", el("span", { class: "ov-more", title: rest.map((r) => (r.sources && sourceLabel(r.sources[0])) || r.title).join("\n"),
            text: `+${rest.length} more` }));
        }
      }
      if (state.regime === "worst") {
        meta.append(el("span", { class: "ov-at" }, ["at ", tex(`\\Delta = \\Theta(${b.regime.point})`)]));
      }
      cell.append(meta);
      return cell;
    }

    // The gap between a pair of bounds is shown by the color of both cells (see the legend), with its name as a
    // tooltip and for screen readers.
    function markGap(lbCell, ubCell, cls) {
      const info = GAP_CLASSES[cls];
      for (const cell of [lbCell, ubCell]) {
        cell.classList.add(`gap-${cls}`);
        cell.title = `${info.label}: ${info.text}`;
      }
      ubCell.append(el("span", { class: "visually-hidden", text: `Gap: ${info.label}` }));
    }

    const button = el("button", { type: "button", class: "filter-toggle regime-toggle", "aria-haspopup": "dialog" });
    const legend = el("ul", { class: "gap-legend", "aria-label": "Colors of the bounds: the gap between them" }, [
      el("li", { class: "gap-legend-title", text: "Gap between the bounds" }),
      ...Object.entries(GAP_CLASSES).map(([id, info]) =>
        el("li", {}, [el("span", { class: `gap-chip gap-${id}`, text: info.label }), ` ${info.text}`])),
    ]);
    const tbody = el("tbody");
    const table = el("table", { class: "results-table overview-table" }, [
      el("thead", {}, [
        el("tr", {}, [
          el("th", { rowspan: "2", scope: "col", text: "Problem" }),
          el("th", { colspan: "2", scope: "colgroup", class: "ov-group", text: "Deterministic" }),
          el("th", { colspan: "2", scope: "colgroup", class: "ov-group", text: "Randomized" }),
        ]),
        el("tr", {}, ["Lower bound", "Upper bound", "Lower bound", "Upper bound"].map((t, i) =>
          el("th", { scope: "col", class: i % 2 === 0 ? "ov-first" : null, text: t }))),
      ]),
      tbody,
    ]);

    function render() {
      const choice = OVERVIEW_REGIMES.find((o) => o.id === state.regime);
      button.replaceChildren(el("span", { class: "filter-label", text: "Max. degree" }),
        el("span", { class: "filter-value" }, [tex(choice.latex)]), el("span", { class: "chevron", "aria-hidden": "true" }));
      button.title = `${choice.title}: ${choice.text} Click to choose another regime.`;
      tbody.replaceChildren(...OVERVIEW_ROWS.map((row) => {
        const name = el("td", { class: "col-problem" }, [problemLink(row.problem, row.name)]);
        if (row.note) name.append(el("div", { class: "sub", text: row.note }));
        const cells = [name];
        for (const randomness of ["deterministic", "randomized"]) {
          const lb = bound(row, "lower", randomness, state.regime);
          const ub = bound(row, "upper", randomness, state.regime);
          const lbCell = boundCell(lb, "lower");
          const ubCell = boundCell(ub, "upper");
          lbCell.classList.add("ov-first");
          markGap(lbCell, ubCell, classOf(lb, ub));
          cells.push(lbCell, ubCell);
        }
        return el("tr", { id: `row-${row.id}` }, cells);
      }));
    }

    // The regime picker: a modal dialog with one option per regime.
    const dialog = el("dialog", { class: "regime-dialog", "aria-labelledby": "regime-dialog-title" });
    const options = OVERVIEW_REGIMES.map((o) => {
      const b = el("button", { type: "button", class: "regime-option", "data-regime": o.id }, [
        el("span", { class: "regime-option-latex" }, [tex(o.latex)]),
        el("span", { class: "regime-option-title", text: o.title }),
        el("span", { class: "regime-option-text", text: o.text }),
      ]);
      b.addEventListener("click", () => {
        state.regime = o.id;
        history.replaceState(null, "", o.id === "worst" ? location.pathname : `#delta=${o.id}`);
        dialog.close();
        render();
      });
      return b;
    });
    const close = el("button", { type: "button", class: "regime-close", "aria-label": "Close", text: "×" });
    close.addEventListener("click", () => dialog.close());
    dialog.append(
      el("div", { class: "regime-dialog-head" }, [
        el("h2", { id: "regime-dialog-title", text: "Choose the maximum degree Δ" }), close,
      ]),
      el("p", { class: "regime-dialog-intro", text: "Runtimes depend on n and Δ. Fix Δ as a function of n to compare "
        + "the bounds as functions of n alone, or take the worst case over all Δ." }),
      el("div", { class: "regime-options" }, options),
    );
    // A click on the backdrop (outside the dialog's box) closes it.
    dialog.addEventListener("click", (e) => {
      const box = dialog.getBoundingClientRect();
      if (e.clientX < box.left || e.clientX > box.right || e.clientY < box.top || e.clientY > box.bottom) dialog.close();
    });
    button.addEventListener("click", () => {
      for (const b of options) b.setAttribute("aria-pressed", String(b.dataset.regime === state.regime));
      dialog.showModal();
      (options.find((b) => b.dataset.regime === state.regime) || options[0]).focus();
    });

    root.replaceChildren(
      el("div", { class: "overview-toolbar" }, [button]),
      legend,
      el("div", { class: "table-scroll" }, [table]),
      el("p", { class: "evo-note", text:
        `Bounds are for general graphs in the ${model} model (${MODEL.text}), simplified to functions of n for the `
        + "chosen Δ. An upper bound is the fastest known algorithm (for Δ = Θ(1) also algorithms for bounded-degree "
        + "graphs); a deterministic algorithm also counts as randomized"
        + (model === "LOCAL" ? ", and a CONGEST algorithm also counts for LOCAL. "
          : ". Only algorithms that work with small messages count, while every LOCAL lower bound also holds in CONGEST. ")
        + "A lower bound is the strongest known one for any graph "
        + "class; a randomized lower bound also holds for deterministic algorithms. For maximal matching, MIS and "
        + "network decomposition a lower bound for a smaller Δ carries over to larger Δ; for colorings and degree "
        + "splitting it does not, since the palette or the allowed discrepancy grows with Δ, and for sinkless "
        + "orientation Δ is the minimum degree. Among results with the same bound, one obtained directly is shown "
        + "first; a bound shown with a reduction is only known through it. Since Δ is only sampled, the worst case is "
        + "approximate." }),
      dialog,
    );
    render();
  }

  // ---------- start ----------

  // The "Problems" and "Models" menus are <details>; close them on an outside click or Escape, and close the
  // other one when one opens.
  const navMenus = [...document.querySelectorAll(".nav-menu")];
  for (const menu of navMenus) {
    menu.addEventListener("toggle", () => {
      if (menu.open) for (const other of navMenus) if (other !== menu) other.open = false;
    });
  }
  if (navMenus.length) {
    document.addEventListener("click", (e) => {
      for (const menu of navMenus) if (menu.open && !menu.contains(e.target)) menu.open = false;
    });
    document.addEventListener("keydown", (e) => {
      const menu = navMenus.find((m) => m.open);
      if (e.key === "Escape" && menu) {
        menu.open = false;
        menu.querySelector("summary").focus();
      }
    });
  }

  renderMath(document.getElementById("problem-text"));
  renderMath(document.querySelector(".illustration figcaption"));
  const footer = document.getElementById("footer-text");
  if (footer && PROBLEM) {
    footer.textContent = (PROBLEM === "network-decomposition" ? FOOTER_DECOMPOSITION : FOOTER).replace(/\s+/g, " ").trim();
  }
  if (PROBLEM) setupProblem();
  else if (document.body.dataset.page === "bibliography") setupBibliography();
  else if (document.body.dataset.page === "reductions") setupReductions();
  else if (document.body.dataset.page === "model") setupOverview(document.body.dataset.model);
  else setupLanding();
})();
