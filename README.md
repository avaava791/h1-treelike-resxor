# avaava791 — results in computational complexity

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24644947.svg)](https://doi.org/10.5281/zenodo.24644947)

Author: avaava791 (independent researcher). Japanese version: [README_ja.md](README_ja.md).

This repository is the public record of results from a long-term research program on the P vs NP problem (circuit lower bounds, proof complexity, and the provability of P vs NP). Each result lives in its own folder under `results/`, with its manuscript, Lean 4 sources, and verification records.

**None of the results here resolves P vs NP or claims to.** Each result states exactly what is proved, in which model, and what is not proved.

## Results

| # | Result | Area | Status | Folder |
|---|---|---|---|---|
| 1 | Exponential lower bound for tree-like Res(⊕) refutations of sparse linear systems with errors encoded by a counter (v0.1.1) | Proof complexity | Proved on paper; part formalized in Lean 4; computer-assisted part not fully independently checked; not peer-reviewed | [`results/h1-treelike-resxor/`](results/h1-treelike-resxor/) |

## Standards for what is published here

- **Lean-checked claims** are marked as such and come with build instructions and the output of `#print axioms`. Only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`) are accepted; anything stated with `sorry` is labeled "statement only".
- **Novelty** is claimed only after a search of GitHub, arXiv, X, and the literature; the search terms and sources are recorded with each result.
- **Every result has a "Claims and their status" table** that separates what is proved, what is computer-assisted, what is cited, and what is open.
- Results are published as they are reached, as dated, versioned records.

## Use of AI

Derivations, computations, checks, Lean formalizations and documents were produced with AI systems (mainly Anthropic's Claude); the author set the direction and made the decisions. Unless stated otherwise in a result's folder, the work has not been reviewed by human experts.

## Citing

Each result folder says how to cite it. Result 1 is archived on Zenodo: this version DOI [10.5281/zenodo.24644947](https://doi.org/10.5281/zenodo.24644947), all versions DOI [10.5281/zenodo.24644946](https://doi.org/10.5281/zenodo.24644946). The root [`CITATION.cff`](CITATION.cff) currently describes Result 1.

## License

Code (`*.lean`, `*.py`, `*.sh`, `*.toml`, configuration `*.json`): Apache-2.0 ([`LICENSE`](LICENSE)). Manuscripts, documentation (`*.md`) and data or logs produced by scripts: CC BY 4.0 ([`LICENSE-TEXT`](LICENSE-TEXT)). A result folder may state further details.

## About the repository name

The repository began as the home of Result 1 (`h1-treelike-resxor`). The name is kept so that existing links and the Zenodo archive keep working.
