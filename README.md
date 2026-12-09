# Online strong edge coloring of graphs

Qian Peng and Peiwei Wu. Preprint, December 10, 2026. Version 1.0.0. [Read the paper](paper/online-strong-edge-paintability.pdf).

In each round Lister offers a new color to a set of living edges. Painter can use it on one induced matching. How many offers per edge guarantee that every edge receives a color?

For graphs of large maximum degree $\Delta$, the strong edge paint number is at most $(2-1/102{,}400{,}000)\Delta^2$. For bipartite graphs the same estimate holds with the side-degree product $\Delta_A\Delta_B$ in place of $\Delta^2$, uniformly in the aspect ratio. Both limiting coefficients are at most $2-2^{-25}$. The proof uses early offers at a priority set to convert missing neighborhood edges into savings under adaptive play. At the strong-neighborhood density this improves the limiting saving from $2^{-35}$ in the companion theorem to $2^{-25}$. [Companion theorem](https://doi.org/10.5281/zenodo.25020049).

For $C_4$-free graphs the online upper bound is $(2+o(1))\Delta^2/\ln\Delta$. For each fixed $t$, excluding $K_{t,t}$ gives $O_t(\Delta^2/\ln\Delta)$. A tree construction makes the coefficient two optimal for the uniform scalar hard-core certificate in the paper. Linear-sized neighborhood cliques give a second obstruction to this certificate.

For a bipartite base of side maximum degrees $a\ge b\ge 1$, replacing every vertex by $t$ independent twins gives an online upper bound of $(1+o(1))abt^2$ as $t^2/\ln(2+a)\to\infty$. Complete bipartite graphs attain the coefficient one.

## Finite verification

Run the following command with Python 3.8 or later. It uses only the standard library and writes the deterministic summary alongside the verifier.

```sh
python3 -B scripts/verify_online_strong_edge.py
```

| Check | Reproduced value |
| --- | --- |
| Early coins | 1,024 graph–offer pairs and four rational sparsities |
| Local Bellman maximization | 249625/262144 across 656 states and 1,245 offer values |
| Physical-game projection | 91,552 branches and 3,514 witnessed losses satisfying (3) |
| Rounded game on the complete bipartite graph with shores 3 and 2 | Risk 319/729 per protected vertex, 4,773 offers, 1,439 states, zero losses |
| Seeded stress games | 720 schedules on 12 hosts, 30,939 rounds, 2,270 loss projections |
| Hard-core law | 12,288 neighborhood subsets and 31 exterior laws |

The script also checks clipped Shearer deletion, whole-neighborhood Gibbs maxima, both scalar barriers, incidence counts in two projective planes, the balanced twin identity, exact slot marginals and the binomial recursion. The finite games in the second, third and fifth rows test properties of the reference law, where a loss can occur. In the fourth row a deterministic choice of reply protects both vertices on every schedule. The paper gives analytic proofs at arbitrary graph order. [Verifier](scripts/verify_online_strong_edge.py) · [Machine-readable results](scripts/verification_summary.json).

## Building the paper

The LaTeX source includes both vector figures. From the repository root run

```sh
SOURCE_DATE_EPOCH=1796860800 tectonic -Z deterministic-mode paper/main.tex
mv paper/main.pdf paper/online-strong-edge-paintability.pdf
```

## Citation and license

Qian Peng (corresponding author, qianpeng@student.unimelb.edu.au) and Peiwei Wu, *Online strong edge coloring of graphs*, 2026. [Citation metadata](CITATION.cff) · [Qian Peng’s ORCID](https://orcid.org/0009-0009-2486-2485) · [Peiwei Wu’s ORCID](https://orcid.org/0009-0008-3096-1669).

The manuscript, figures and citation material use CC BY 4.0. The Python verifier and its output use the MIT License. [License terms](LICENSE).
