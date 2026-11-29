# Envy-free allocation of indivisible chores

Two preprints by Seth Rehwaldt establish complete strong envy-freeness up to any chore (EFX₀) for three agents with nonnegative additive costs under two restrictions on the cost columns. Strong EFX tests deletion of every owned chore, including chores of zero cost. The existence theorems are formalized over linearly ordered commutative rings.

For the Lean proofs, verification code, and reproducibility materials, cite the [v1.0.0 Zenodo archive (DOI 10.5281/zenodo.24643440)](https://doi.org/10.5281/zenodo.24643440).

| Preprint | Files |
| --- | --- |
| **Envy-free up to any chore with three agents and at most three exceptional items.** All but at most three physical chores share one cost column. | [aiXiv](https://aixiv.science/abs/aixiv.261129.000004), [PDF](papers/three_exception_chores_efx/preprint.pdf), [LaTeX](papers/three_exception_chores_efx/preprint.tex), [reproducibility supplement](papers/three_exception_chores_efx/preprint_supplement.zip) |
| **The Agent Threshold for EFX with Three Types of Indivisible Chores.** At most three cost columns may occur, each with arbitrary multiplicity. The paper also gives a four-type family that forces unbounded imbalance. | [aiXiv](https://aixiv.science/abs/aixiv.261129.000005), [PDF](papers/three_type_chores_efx/main.pdf), [LaTeX](papers/three_type_chores_efx/main.tex), [companion verification guide](papers/three_type_chores_efx/README.md) |

The three-exception proof imports the three-type proof. The hypotheses describe different classes of instances.

## Reproduce the results

From the repository root, use Python 3.12 and Lean 4.36.0 with its `lean` and `lake` on `PATH`. Both Lean packages use the Lean core library.

```sh
# Three types. Exact certificate replay and Lean build.
python3 -I -B papers/three_type_chores_efx/three_type_chores_master_verify.py
(cd papers/three_type_chores_efx/lean && lake --no-cache --wfail build)

# Three exceptions. Exact arithmetic audits and Lean theorem check.
python3 -I -B research/round17_verify.py
python3 -I -B research/round17_ag_audit.py
python3 -I -B research/lean_three_exc/audit/replay.py
```

The three-type verifier checks 250 cases. The three-exception verifiers check 21 domains and 765 Farkas identities. The final two-repeated-type experiment printed by the second audit is exploratory.

For a separate kernel check of the literal deletion formulation, put `leanexport` (export format 3.1.0) and `nanoda_bin` 0.4.17 on `PATH` and, after the three-exception Lean build, run:

```sh
python3 -I -B papers/three_exception_chores_efx/verify_publication.py
```

The expected result is 4,610 declarations checked by Nanoda. The [supplement instructions](papers/three_exception_chores_efx/REPRODUCE.txt) include archive checksum verification. The public Lean statements are [the three-type theorem](papers/three_type_chores_efx/lean/ThreeTypeChoresEFX/MainTheorem.lean), [the three-exception theorem](research/lean_three_exc/ThreeExc/ThreeExcMain.lean), and [the literal deletion formulation](papers/three_exception_chores_efx/PublicationCheck.lean).

## License

The Lean and Python code, certificates, and data are under the [MIT License](LICENSE-MIT). The manuscripts and documentation are under [CC BY 4.0](LICENSE-CC-BY-4.0). The [licensing notice](LICENSE) also applies to files in the supplement.
