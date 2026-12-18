# Large denominators and optimal multiplicities in fractional graph coloring

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25364391.svg)](https://doi.org/10.5281/zenodo.25364391)

**Quinn Arnold** · Bryant University

[Paper (PDF)](paper.pdf) · [LaTeX source](tex/) · [Lean 4 formalization](lean/)

## Abstract

Let $D_n$ be the largest reduced denominator of the fractional chromatic number of a graph on $n$ vertices. We prove that $\log_2 D_n=\frac{1}{2} n\log_2 n-\Theta(n)$, so the classical determinant bound is tight up to a factor $2^{O(n)}$. Previous lower bounds were exponential; the best, which follows from the tower formula of Xu and Zhu, is $D_n\ge 3^{n/3-O(\log n)}$ for every sufficiently large $n$. Our construction starts with graphs for which the denominator is one, yet every optimal coloring must give each vertex many colors. For every sufficiently large $n$ we construct an $n$-vertex graph of fractional chromatic number three whose optimal multiplicities are precisely the positive multiples of an integer $q\ge n^{n/2}2^{-O(n)}$. Adding one specified edge raises the fractional chromatic number by $(1+o(1))/(3q)$, forcing a reduced denominator of at least $(3-o(1))q$.

## Contents

| Path | Contents |
|---|---|
| `paper.pdf` | The paper |
| `tex/` | LaTeX source (`main.tex`, `refs.bib`, `main.bbl`) |
| `lean/` | Lean 4 formalization of the main theorems, with build notes in `lean/README.txt` |

## Checking the proofs

Theorems 1 and 2 are formalized in Lean 4. The historical comparisons, the lower bound on cover size and the explicit rate at the end of Appendix A are paper arguments; see `lean/README.txt`. The formalization depends only on Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`). With [elan](https://github.com/leanprover/elan) installed:

```sh
cd lean
lake exe cache get
lake build Theory.ColorPaper
lake env lean Check.lean
```

## How this work was produced

The results were obtained by an autonomous AI research system designed by the author. The final section of the paper describes how they were produced and verified.

## Citation

Cite as: Quinn Arnold, *Large denominators and optimal multiplicities in fractional graph coloring*, Zenodo, 2026, [doi:10.5281/zenodo.25364391](https://doi.org/10.5281/zenodo.25364391). See also [`CITATION.cff`](CITATION.cff) or GitHub's "Cite this repository" button.

```bibtex
@misc{arnold2026denominators,
  author       = {Arnold, Quinn},
  title        = {Large denominators and optimal multiplicities in fractional graph coloring},
  year         = {2026},
  publisher    = {Zenodo},
  doi          = {10.5281/zenodo.25364391},
  url          = {https://doi.org/10.5281/zenodo.25364391},
  note         = {Preprint. Code: https://github.com/quinnarnold/fractional-coloring-denominators}
}
```

## License

The paper and its LaTeX source (`paper.pdf`, `tex/`) are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The Lean code (`lean/`) is licensed under the [Apache License 2.0](LICENSE).
