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

Lean 4.36.0 (commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9), Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842 and the exact dependency pins in lake-manifest.json. The operational Lake package name retains the historical v5 name intentionally; the frozen protected source version is v6. Do not change import paths, helper definitions, universe names, challenge, Lake manifest, toolchain or comparator configuration when publishing this already checked source.

First run sha256sum -c SHA256SUMS and sha256sum -c OPERATIVE_SHA256SUMS.txt. Then use lake build (FullSolution and Verify), and build Challenge separately (its 30 intentional holes are allowed by its designated build flags). For an independent normal strict source replay, replay_v6.sh uses pinned external Mathlib dependencies, trust 0 and warnings-as-errors and records fresh proof/signature evidence. It is not the protected Comparator.

Use the official protected Comparator environment for lake comparator --config comparator.json --paranoid with sandbox enabled; do not disable the sandbox or substitute ordinary compilation for this gate. The Comparator may not be installed by a stock Lean toolchain alone. The exact operative bytes were protected-checked in the frozen version 6 package: exit 0; 30/30 targets; all six bundled kernels accepted. A separate fresh strict source replay checked 48/48 project modules, zero stderr, exact statement signatures, and standard axioms only (propext, Classical.choice, Quot.sound). No custom axioms, no proof holes outside the challenge. See VERIFICATION.md for the precise provenance and release gate.

## Source-preserving documentation overlay

All operative Lean files and build/Comparator controls are byte-identical to those in the frozen v6 package, recorded in OPERATIVE_SHA256SUMS.txt. This standalone package preserves the checked operative sources and includes the statement crosswalk and reproducibility controls. The enclosing archive itself has not undergone a separate protected replay. Its exact source is unchanged.

Proof license: Apache-2.0 (LICENSE). John Tripodo directed the research. AI systems performed substantial derivation, code generation, formalization and checking. The contribution is primarily AI-generated; none of it has been personally checked and understood by a human. Independent AI checks and kernel replay do not constitute human verification.
