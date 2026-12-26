# Verification scope — modern module port v8 (six auxiliary proof obligations)

Donor public source pin: `82b8a0eb7bb1c09905bd3c555abc6be8c70e7166`. The connector-fetched public `SHA256SUMS` is byte-identical to the local original; all original manifest entries verified. The 51 Lean source files in this port revert exactly to the donor bytes after deleting `module`, the added `public` import modifiers, and the one added exposed public section where applicable. `PORT_SOURCE_RECEIPT.json` records each pair of hashes. Toolchain, Lake config/manifest, original 30 Comparator target statements, source order, and mathematical theorem crosswalks are unchanged. V8 adds six explicit auxiliary proof obligations to the Comparator configuration. No proof or target statement was edited.

## Port-specific ordinary strict replay (PASS)

Fresh complete project-source rebuild with Lean 4.36.0 (`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`), Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, pinned dependency objects, `--trust=0 -DwarningAsError=true -j1 -t0`, except the statement-only Challenge allows its exactly 30 intentional `sorry` warnings. All 51 files (48 solution modules, both signature readers, and Challenge) compiled successfully, with zero stderr on every file. Verify prints all 30 target axiom inventories in exact Comparator order; only standard `propext`, `Classical.choice`, `Quot.sound` occur. There are no proof holes in the solution. Challenge and solution signature outputs match byte-for-byte (27,493 bytes, SHA256 `7f1d68213fd41a65514ef6eb375d76fa74e7c3eb2df6329e74734550a9c3b545`). Removing only the twelve new `@[expose] ` display prefixes recovers the exact frozen-v6 27,373-byte signature (SHA256 `dfbe00d91737408350d031ee7ac305ced3122830632d46a9315976964d306645`). Ordinary local raw-expression preflight visited 1,709 declarations across the two environments with zero mismatches (not protected Comparator).

## Protected Comparator (blocked on this host; not a new pass)

Standard protected invocation `lake comparator --config comparator.json --paranoid` was attempted in a separate clean copy with pinned dependencies and the sandbox enabled. Exit 1 before dependency resolution completed: `bwrap: Can't create file /root: Read-only file system`; `error: Child exited with 1`. No sandbox bypass or export substitute was used. This is a host sandbox failure, not a statement or kernel-rejection finding. **The modern port must receive a new protected Comparator pass on a compatible host before claiming protected acceptance.**

The frozen original v6 had a protected pass (30/30 targets, all six bundled kernels) reported in the donor verification, on 2026-12-25, gzip protected-log SHA256 `f2d1bdc57bfeaacd5b599459fa0d38354672374adf6198da2a40fb8c00af7569`. This provenance does not transfer automatically to new module headers. The 30 targets and scope limitations in RESULT_MAP.md remain the same; no broader manuscript or human-review claim.

## Modern v7 registry failure and v8 scoped repair

Palomar run 51878064474 installed Lean 4.36.0 and built the solution successfully (4,406 jobs). Its comparator rejected `Symconf59.component_chart_exists` because the separately built canonical challenge and solution helper proof terms had different export identities. The bundled Lean 4.36 `Lake.Check.Compare.compareAt` compares complete non-target constant records including theorem proof bodies. The v8 diagnostic used the actual canonical challenge module name from that run and the unchanged compiled solution exports, reproduced the cited failure, and identified these six same-statement theorem constants:

- `Symconf59.component_chart_exists`
- `SymconfGeneral.row_gram_sum`
- `SymconfGeneral.rowLeave_binary`
- `SymconfGeneral.binary_leave_graph_two_regular`
- `SymconfGeneral.Incidence.transpose`
- `Symconf59.CycleLayout.move._proof_2`

All six are additional theorem proof obligations in comparator.json, including the compiler-generated proof of a shared helper definition. None is an added axiom or an omitted definition. All 30 manuscript targets, all 51 Lean files, dependency and toolchain pins, and three permitted standard axioms are unchanged. The actual bundled comparison and checkAxioms diagnostic returned PASS for 36 target theorems; no protected v8 acceptance or additional manuscript statement is claimed. Only a new protected registry run can establish that.
