# The leave lattice of deficiency-two symmetric configurations — Lean companion

Standalone Lean companion to the paper by John Tripodo (independent researcher, ORCID 0009-0006-9180-4953).

## What is proved

The source starts with an actual square binary incidence matrix of order v=k(k-1)+3, both margins k, and no pairwise overlap exceeding one. It proves 30 advertised finite-dimensional statements concerning the common cycle profile, block linkage, divisor-minimal strata, the divisor-core lattice and exact nesting, parity and residue rules, ten finite norm witnesses, culminating in the unconditional exclusion of degree/order pairs (15,213), (18,309), (24,555), (34,1125). No leave layout, parity result, norm witness or automorphism is assumed in that final endpoint.

- Main Theorem 7: the protected actual_core_incidence target gives the selected literal regular incidence, its size, degree bound and gap; the statement that its leaves are exactly the selected cycles is a written consequence. The written logarithmic chain bound is not a separately protected target.
- Corollary 6: the protected residue theorem is for positive divisors of a divisor-minimal length a. The paper's broader positive-divisor statement for a*n_a is written. In particular the formal excluded 121 divisor is of a, not independently of a*n_a.
- Theorem 14 general number-field norm criterion is written only; finite witness targets and the unconditional four exclusions are formalized. Lemma 2 and parts of Theorem 9 (recurrence/counting) have other kernel-checked proofs but are not among these 30 Comparator targets.
- Automorphism, general number-field norm, density and higher-deficiency theory remain written. The order-75 and order-113 proofs use older separate Lean packages. The separate order-135 analysis is not part of this release.

RESULT_MAP.md, THEOREM_MAP.json, and formalization.yaml are precise statement crosswalks. FullSolution.lean exports the proof; Verify.lean prints the thirty axiom inventories. Challenge.lean independently states the 30 targets with deliberately open bodies; this is the challenge, not the solution.

## Toolchain and reproducibility

Lean 4.36.0 (commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9), Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842 and the exact dependency pins in lake-manifest.json. The Lake package name retains the historical v5 name intentionally. The original protected pin is v6; this is the modern module-header port with explicit helper obligations (v8). Import paths, declarations, proof text, universe names, Lake manifest and toolchain remain unchanged. The 30 manuscript targets remain unchanged; six helper theorem obligations are additionally checked. Each Lean source was independently checked to recover the exact donor bytes after removing only the modern header/exposure changes.

First run sha256sum -c SHA256SUMS and sha256sum -c OPERATIVE_SHA256SUMS.txt. Then use lake build (FullSolution and Verify), and build Challenge separately (its 30 intentional holes are allowed by its designated build flags). For an independent normal strict source replay, replay_v7.sh uses pinned external Mathlib dependencies, trust 0 and warnings-as-errors and records fresh proof/signature evidence. It is not the protected Comparator. The historical replay_v6.sh is retained only for donor provenance; use replay_v7.sh for this port.

Use the official protected Comparator environment for lake comparator --config comparator.json --paranoid with sandbox enabled; do not disable the sandbox or substitute ordinary compilation for this gate. The Comparator may not be installed by a stock Lean toolchain alone. The original v6 operative bytes were protected-checked: exit 0, 30/30 targets, all six bundled kernels accepted. This is not a protected pass for the modern port. Palomar built the v7 modern port successfully but rejected a duplicated helper proof-term mismatch. V8 retains every Lean source byte and adds six explicit helper theorem proof obligations; scope and target requirements are strengthened. Local actual comparison and axiom diagnostic passed 36 targets, but the v8 protected check is still pending. See VERIFICATION.md for the port-specific strict rebuild and protected-attempt evidence, and PORT_SOURCE_RECEIPT.json for exact header-only reversibility.

## Source-preserving modern module port

All 51 Lean files use modern `module` headers, with original imports made public and declaration bodies exposed via the same convention as the registered ORACLE companion. These are source-header changes only; deleting them recovers the original public v6 source bytes exactly. The 30 named manuscript targets remain identical. The v8 Comparator config adds six explicit auxiliary proof targets, not new manuscript claims. Build configuration, toolchain and dependency pins are byte-identical. The new manifests fingerprint this port; the earlier public pin remains unchanged. A protected pass of the port is not inferred from its donor.

Proof license: Apache-2.0 (LICENSE). John Tripodo directed the research. AI systems performed substantial derivation, code generation, formalization and checking. The contribution is primarily AI-generated; none of it has been personally checked and understood by a human. Independent AI checks and kernel replay do not constitute human verification.
