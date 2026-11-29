# The Agent Threshold for EFX with Three Types of Indivisible Chores

**Author:** Seth Rehwaldt  
**Status:** Formally verified in Lean 4.36.0 (zero `sorry`, zero `native_decide`, zero custom axioms, zero Mathlib dependencies) and cross-verified by a standalone zero-float Python verifier.

[aiXiv preprint](https://aixiv.science/abs/aixiv.261129.000005) · [Zenodo verification archive (DOI 10.5281/zenodo.24643440)](https://doi.org/10.5281/zenodo.24643440)

## Main Results

1. **Theorem 1 (`ThreeTypeChoresEFX.three_agents_three_chore_types_efx0`):**  
   For every linearly ordered commutative ring $R$ with $0 < 1$ (including $\mathbb{Z}, \mathbb{Q}, \mathbb{R}$), every chore count $m \in \mathbb{N}$, and every $3$-agent additive chore instance with at most $T \le 3$ distinct chore types and arbitrary nonnegative costs (including zero-cost chores and ties), a complete strong $\mathrm{EFX}_0$ allocation exists.  
   Combined with He & Tao (`arXiv:2606.08872`, disproving $T = 3$ for every $n \ge 4$), this settles the exact dichotomy: complete strong $\mathrm{EFX}_0$ always exists for $T = 3$ additive chore types if and only if $n \le 3$.
2. **Theorem 2 (`ThreeTypeChoresEFX.four_types_efx0_exists` & `four_types_unbounded_imbalance`):**  
   On $T = 4$ chore types with multiplicities $(1, 1, 12M, 1)$ and strictly positive cost matrix $C(M)$, complete strong $\mathrm{EFX}_0$ exists for every $M \ge 1$, yet for every $M \ge 15$, *every* complete strong $\mathrm{EFX}_0$ allocation forces type-2 bundle spread $\max_{i,j}|a_i - a_j| \ge M - 2$ (tight at $M = 15, 16$), refuting all bounded-seed equal-padding proof schemes at $T \ge 4$.
3. **Theorem 3 (Positive Integral $m = 7$ Algorithmic Obstructions):**  
   Explicit strictly positive integral $m = 7$ witnesses (`MINIMUM`, `MAXIMUM`, `RECUT`) plus $m = 6$ envy-cycle and $m = 9$ triple-padding counterexamples proving that neither monotone cost-Pareto direction nor $2$-agent recuts with sink release preserves $\mathrm{EFX}_0$ extendability.

## Referee guide

Start with the main theorem and the definition of a chore type in the manuscript. In the proof, shared cheapest types reduce by insertion. Distinct cheapest types reduce to two ordering profiles and five multiplicity classes for each of three types. Each of the resulting 250 cases supplies a seed allocation valid after equal padding. The formal checker proves that its candidate covers combine across the three agents. The four-type family bounds the spread of every fair allocation and explains where this proof technique stops.

For a source-level check, read `IsEFX0` and `HasAtMostThreeTypes` in `Defs.lean`, then `three_agents_three_chore_types_efx0` in `MainTheorem.lean`. Run both commands below. The Python verifier reads the certificate data directly, and also checks the finite algorithmic obstructions.

## Repository Contents

- `main.tex` / `refs.bib`: Publication-ready AMS LaTeX manuscript and BibTeX bibliography.
- `three_type_chores_master_verify.py`: Standalone standard-library, zero-float Python 3 verifier (passes all 6 audits in ~1.5s, including AST check for zero floats and zero `/` operators).
- `lean/`: Zero-dependency Lean 4.36.0 formalization (`OrderedRing.lean`, `Defs.lean`, `Insertion.lean`, `CertData.lean`, `CertEngine.lean`, `Barriers.lean`, `MainTheorem.lean`).

## Exact Reproduction Commands

### 1. Lean 4.36.0 Kernel Verification
```bash
cd lean && lake build
```
Expected: `Build completed successfully (18 jobs)` with zero errors, zero warnings, and `#print axioms` reporting only `[propext, Classical.choice, Quot.sound]`.

### 2. Standalone Zero-Float Python Verification
```bash
python3 -I -B three_type_chores_master_verify.py
```
Expected: `ALL 6 EXACT ZERO-FLOAT AUDITS PASSED`.

### 3. Build PDF Manuscript
```bash
pdflatex main.tex && bibtex main && pdflatex main.tex && pdflatex main.tex
```

## Frozen SHA-256 Checksums

| File | SHA-256 |
|---|---|
| `three_type_chores_master_verify.py` | `6bf7a27d076bc246644c7c4e35140a716b3b641d32c7c0ab018a80cb28d20218` |
| `lean/lakefile.toml` | `8b76b426ff3252df3c88b9665e8a170d7e581162a14f7cbe4b7e84b3cfdea1f3` |
| `lean/lean-toolchain` | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
| `lean/ThreeTypeChoresEFX.lean` | `6d7e50cc539b8d80d56f84418d4a2862fbf1916bc86631ef904f3320dc6aa65e` |
| `lean/ThreeTypeChoresEFX/OrderedRing.lean` | `59aa12d2f0f202b2f7f437db3759c19d9d8609e4587b77241af05f0391354e9e` |
| `lean/ThreeTypeChoresEFX/Defs.lean` | `e0ef2e6e923061b21c06b085d3e991ed9b063548cdbee70eeee5cbe8ba76e850` |
| `lean/ThreeTypeChoresEFX/Insertion.lean` | `81547eacc2ec4ab8bc1e85e2fd87d0933b8eec5f06848fd057ab885ad0900e5a` |
| `lean/ThreeTypeChoresEFX/CertData.lean` | `d9b2ba99b149c68dfcf1c0be67ac8e71b7d6e40f06e18829599561401003d30b` |
| `lean/ThreeTypeChoresEFX/CertEngine.lean` | `74b7a7a5137fa6a3cd84458caa18741828aa769bee7287675c2baa7038bf08f2` |
| `lean/ThreeTypeChoresEFX/Barriers.lean` | `92c2a6ed255fbe487de3922720d0808c378497610a95792eedb0bd8f26ce0ff7` |
| `lean/ThreeTypeChoresEFX/MainTheorem.lean` | `4a4f28700f56fdd4afc1ee4b63417832ee8efcdcf0538d6cb7ec959dc90b28c2` |
