# Paper-to-Lean result mapping

The table maps the original 30 manuscript Comparator targets (v6 protected pass; modern v8 protected run pending). Six additional checked helper proof targets are listed in VERIFICATION.md and are not new manuscript claims. A row is an exact formal declaration, not a guarantee of the entire corresponding manuscript theorem. See the scope column. The main paper has 27 statements; separate order-135 supplement retains Theorem 27 and is not formalized here.

| paper label / number | Lean declaration | exact scope | status |
|---|---|---|---|
| thm:stratum (3) | `SymconfGeneral.actual_Cstar` | Divisor-minimal stratum theorem | protected v6 PASS |
| thm:stratum (3) | `SymconfGeneral.actual_minimal_neighbour_multiple` | Supporting exterior-cycle multiple | protected v6 PASS |
| thm:crossstratum (4) | `SymconfGeneral.actual_cross_lcm` | Cross-stratum LCM | protected v6 PASS |
| thm:crossstratum (4) | `SymconfGeneral.actual_cross_capacity` | Aggregate cross-stratum bound | protected v6 PASS |
| cor:11 (6) | `SymconfGeneral.actual_minimal_length_divisor` | Divisibility/residue preparation | protected v6 PASS |
| cor:11 (6) | `SymconfGeneral.actual_minimal_length_divides_norm` | Divisibility of literal stratum size t(t−1)+3 | protected v6 PASS |
| cor:11 (6) | `SymconfGeneral.actual_minimal_divisor_residue` | Residue restriction | protected v6 PASS |
| cor:11 (6) | `SymconfGeneral.actual_minimal_not_eleven_sq` | Excluded square of eleven | protected v6 PASS |
| cor:11 (6) | `SymconfGeneral.actual_forbidden_primePower` | Forbidden prime powers | protected v6 PASS |
| cor:11 (6) | `SymconfGeneral.actual_eleven_power_requires_eleven` | Literal eleven cycle | protected v6 PASS |
| lem:block (1) | `SymconfGeneral.component_degree_rotate` | Supporting block margin rotation | protected v6 PASS |
| thm:crossstratum (4) | `SymconfGeneral.actual_component_cross_card` | Actual pair cross cardinality | protected v6 PASS |
| thm:crossstratum (4) | `SymconfGeneral.actual_component_cross_cycles` | Literal opposite cycle match | protected v6 PASS |
| lem:block (1) | `SymconfGeneral.outside_component_unique` | Single exterior cycle neighbor; also supports Thm 4 | protected v6 PASS |
| thm:stratum (3) | `SymconfGeneral.normalized_budget` | Normalized exterior resource inequality | protected v6 PASS |
| thm:stratum (3) | `SymconfGeneral.actual_normalized_capacity` | Literal exterior budget | protected v6 PASS |
| sec:leave (2 (section)) | `SymconfGeneral.original_match_cycle_components` | Integer trace common leave lengths, preceding Lemma 1 | protected v6 PASS |
| thm:stratum (3) | `SymconfGeneral.points_multiplicity` | Exact multiplicity cardinality | protected v6 PASS |
| thm:stratum (3) | `SymconfGeneral.eligible_cardinality` | Exact exterior eligible cardinality | protected v6 PASS |
| thm:ideal (7) | `SymconfGeneral.actual_core_incidence` | Literal incidence and quadratic degree gap | protected v6 PASS |
| thm:ideal (7) | `SymconfGeneral.actual_lengths_lcm` | LCM closure | protected v6 PASS |
| thm:ideal (7) | `SymconfGeneral.actual_strict_core_nesting` | Strict degree nesting | protected v6 PASS |
| thm:ideal (7) | `SymconfGeneral.actual_core_is_principal` | Principal ideal after selecting any divisor | protected v6 PASS |
| thm:ideal (7) | `SymconfGeneral.actual_lengths_maximum_eq_lcm` | Actual maximum equals global LCM | protected v6 PASS |
| thm:ideal (7) | `SymconfGeneral.pointsDividing_gcd` | Exact meet of divisor ideals | protected v6 PASS |
| thm:ideal (7) | `SymconfGeneral.actual_core_join` | Exact join of divisor ideals | protected v6 PASS |
| thm:parity-lattice (17) | `SymconfGeneral.actual_principal_cumulative_parity` | Actual cumulative parity with exceptional six | protected v6 PASS |
| thm:parity-lattice (17) | `SymconfGeneral.actual_full_parity_inversion` | Actual full parity inversion | protected v6 PASS |
| thm:norm (14 (finite specialization); Appendix F) | `SymconfGeneral.FiniteTrace.actual_trace_norm_even` | Inert local test for the ten exact certified recurrence contexts only, not the full general cyclotomic theorem | protected v6 PASS |
| thm:fourcases (28) | `SymconfGeneral.FiniteTrace.actual_four_case_exclusion` | Unconditional four nonexistence statements | protected v6 PASS |
