# Contributing

Thanks for helping with the formalization.

## Ground rules

1. **No `sorry`, `admit`, `axiom`, `constant`, `opaque`, or `unsafe`.**
   The audit in `scripts/audit.py` rejects them.
2. **No fake proofs by explosion.**  Do not introduce `False`, `False.elim`,
   `absurd`, or an inconsistent hypothesis to prove a theorem.  Conditional
   theorems are fine only when the hypothesis is a clearly documented open
   statement (as in `Legendre/Conditional.lean`).
3. **No PDFs and no long verbatim excerpts** of copyrighted papers.  Link to
   the publisher/arXiv instead.
4. **Update the progress table.**  Any new formalized step must be added to
   `docs/proof-map.md` and the table in `README.md`.
5. **Target the `review` branch**, never `master`.
6. **Record ported formalization code.**  If you port or adapt code from
   another project, add an entry to the "Reused and adapted formalizations"
   section of `README.md` (upstream URL, pinned commit, license, destination
   paths). Give every source a prominent numbered **owner/repository** heading,
   using the same commit/license/local-path/adaptation fields. Keep the existing
   registration order, append new repositories, and group later ports from the
   same repository under its existing heading. Keep each repository heading
   visible and put its details in a separate `<details open>` block (expanded
   by default). Retain the upstream license text and keep the attribution in the
   adapted files.  This is required for every port, not only for Nagura.

7. **Use layer directories for new Layer 5 and later work.** Place implementation
   modules in `Legendre/LayerN/` and keep `Legendre/LayerN.lean` as the public
   entry point. Layer 5 statements now live in `Layer5/Statements.lean`; Layer 6
   and 7 directories are reserved for future proofs/certificates.
8. **Keep literature comparisons current.** Update both READMEs, the proof map,
   and `docs/literature-comparators.json` for a changed milestone or source file.
   Preserve exponent, hypotheses and finite/eventual scope. A statement bridge
   must not be presented as a proof of the open input. Run the comparator checks.

## Local checks

```bash
lake exe cache get
lake build
lake env lean Legendre/Tests/Layer3.lean
lake env lean Legendre/Tests/Layer4.lean
python3 scripts/audit.py
python3 scripts/check_literature.py
```

On Windows:

```powershell
pwsh -File scripts/verify.ps1
```

## Adding a literature step

If you want to formalize a new paper's theorem:

1. Add the exact statement as a `Prop` — coarse conditional form in
   `Legendre/Conditional.lean`, and (for Layer 5 papers) the paper-exact
   constants, range and `+ε` convention in `Legendre/Layer5.lean`; see the
   `*Paper` definitions and their `*_iff` bridge theorems.
2. If you have a complete proof, put it in a new module and import it from
   `Legendre.lean`.
3. In `Legendre/Audit.lean`, add `import all` for each new module and
   `#print axioms` for each theorem you write. Use `#audit_private_axioms`
   for private names. The audit discovers tactic-generated helpers
   (`_proof_*`, `_simp_*`, `_abel_*`) from the compiled modules.
4. Add the bibliographic row (with DOI/arXiv) to `docs/literature.md` and the
   proof map.
5. If the step ports or adapts external formalization code, record it in the
   "Reused and adapted formalizations" section of `README.md` (ground rule 6).
6. Open a PR to `review`.

## Style

* Follow mathlib naming and formatting conventions.
* Keep comments mathematically precise; do not describe an unproved statement
  as “proved”.
* Prefer small, composable lemmas over long tactic blocks.
