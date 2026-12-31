// Typeset mathematics on the documentation site.
// 1. TeX statements that lean-pkg writes as ```latex code blocks (docs/verification.md,
//    docs/coverage.md) are shown typeset, with the exact TeX source kept under a toggle.
//    The generated Markdown is not modified, so `lean-pkg page --check` stays valid.
// 2. Inline $...$ / \(...\) and display $$...$$ / \[...\] elsewhere on a page are typeset.
// MathJax never touches <pre>/<code>, so Lean code stays literal. \require and the html
// extension (\href, \class, ...) are disabled: statement text cannot add links or markup.
(function () {
  function convertTexBlocks(root) {
    var codes = (root || document).querySelectorAll("pre > code.language-latex, div.language-latex pre > code");
    codes.forEach(function (code) {
      var box = code.closest("div.language-latex") || code.closest("pre");
      if (!box || box.dataset.texDone) return;
      box.dataset.texDone = "1";
      var shown = document.createElement("div");
      shown.className = "math-statement";
      shown.textContent = code.textContent;          // text node: no HTML is interpreted
      var details = document.createElement("details");
      details.className = "math-source";
      var summary = document.createElement("summary");
      summary.textContent = "TeX source";
      box.parentNode.insertBefore(shown, box);
      box.parentNode.insertBefore(details, box);
      details.appendChild(summary);
      details.appendChild(box);
    });
  }
  // Hand-written pages use the two forms of math that GitHub renders without losing backslashes:
  // a ```math block and $`...`$. Here they become display and inline formulas (text nodes only).
  function convertGithubMath(root) {
    (root || document).querySelectorAll("pre > code.language-math, div.language-math pre > code").forEach(function (code) {
      var box = code.closest("div.language-math") || code.closest("pre");
      var shown = document.createElement("div");
      shown.className = "math-display";
      shown.textContent = "\\[" + code.textContent.trim() + "\\]";
      box = box.closest(".code-wrap") || box;            // code.js may have added a Copy button
      box.parentNode.replaceChild(shown, box);
    });
    (root || document).querySelectorAll("code").forEach(function (code) {
      var a = code.previousSibling, b = code.nextSibling;
      if (!a || !b || a.nodeType !== 3 || b.nodeType !== 3 || !/\$$/.test(a.data) || !/^\$/.test(b.data)) return;
      a.data = a.data.slice(0, -1);
      b.data = b.data.slice(1);
      code.parentNode.replaceChild(document.createTextNode("\\(" + code.textContent + "\\)"), code);
    });
  }
  var typesetHref = null;   // the page MathJax has already typeset
  window.texBlocks = { convert: convertTexBlocks };
  window.MathJax = {
    loader: { load: ["[tex]/boldsymbol"] },
    tex: {
      inlineMath: [["$", "$"], ["\\(", "\\)"]],
      displayMath: [["$$", "$$"], ["\\[", "\\]"]],
      processEscapes: true,
      packages: { "[+]": ["boldsymbol"], "[-]": ["require", "autoload"] }
    },
    options: { ignoreHtmlClass: "math-source|no-math" },
    startup: {
      ready: function () {
        convertTexBlocks(document);
        convertGithubMath(document);
        MathJax.startup.defaultReady();
        typesetHref = location.href;
      }
    }
  };
  // MkDocs Material instant navigation: re-run on every page change.
  if (typeof document$ !== "undefined") {
    document$.subscribe(function () {
      // The first emission is the initial page, which MathJax's startup typesets itself.
      if (!window.MathJax || !MathJax.typesetPromise || location.href === typesetHref) return;
      convertTexBlocks(document);
      MathJax.startup.output.clearCache();
      MathJax.typesetClear();
      MathJax.texReset();
      MathJax.typesetPromise().then(function () { typesetHref = location.href; });
    });
  }
})();
