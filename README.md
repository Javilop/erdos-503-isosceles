# Erdős #503 · Six exact values for isosceles sets

[Read the paper](paper.pdf) · [LaTeX source](paper.tex) · [Lean 4](formal) · [Integer checks](checks/gauss.py) · [Public runs](https://github.com/Javilop/erdos-503-isosceles/actions)

Javi Lopez · 22 December 2026

How many points can one place in real Euclidean space if every three distinct points must have at least two of their three pairwise distances equal? We prove the following exact maxima for [Erdős #503](https://www.erdosproblems.com/503).

| Dimension | 25 | 29 | 33 | 37 | 41 | 45 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Maximum | 326 | 436 | 562 | 704 | 862 | 1036 |

This is a partial answer. The six maxima apply to the original question, which allows the distances to vary from one triple to the next.

## The proof

The lower bound comes from the edge midpoints of a regular simplex together with their centroid. The new upper bound concerns sets having at most two distances in total. In any dimension $d\ge5$ congruent to 1 modulo 4, such a set with squared distances $2a,2b$ for positive integers $a<b$ and $ab\equiv 2\pmod4$ has at most $d(d+1)/2+1$ points.

[Lee and Yu](https://arxiv.org/abs/2612.35306v1) obtained upper bounds with additive constants 3 and 2 in these two residue classes modulo 8. At the critical size their rank comparison leaves an equality case. We track the parity of half the weight of an affine relation. Computing one finite sum in two ways gives opposite signs, excluding that equality case.

The [Larman–Rogers–Seidel theorem](https://doi.org/10.1112/blms/9.3.261) and the [relative bound of Bu et al.](https://arxiv.org/abs/2610.40367v1) restrict the ratios at that size in the six dimensions. [Yi, Corollary 1.5](https://arxiv.org/abs/2611.05421v2), then gives the isosceles maxima. We make no claim to determine the exact maximum restricted to two distances in these dimensions.

## Verification

The full argument is in the article. The Lean project verifies the finite quadratic obstruction. In [Transfer.lean](formal/Transfer.lean), `Isosceles.Encoding` describes a sign-preserving map out of an orthogonal complement with a specified coset criterion. Lean derives cancellation and the fibre sizes, evaluates the sums, rules out such an encoding for every $d=4s+1$, and checks the numerical implications of the rank and ratio constraints. The deduction of the maxima assumes the geometric inputs. The lattice extraction, matrix identities and geometric results cited in the paper are written arguments.

From the repository root, with Python 3, Poppler, TeX and Lean 4.36.0 available, run

```sh
sha256sum --check SHA256SUMS
python3 -B checks/gauss.py
bash checks/build.sh
cd formal
lake exe cache get $(awk '$1 == "public" && $2 == "import" && $3 ~ /^Mathlib\./ {print $3}; $1 == "import" && $2 ~ /^Mathlib\./ {print $2}' *.lean | sort -u)
lake build
bash ci/check.sh
```

The Python checks use integer arithmetic and include six negative controls. The Lean tests inspect 17 axiom reports, reject 12 altered signatures and replay the proof in a fresh kernel. The [workflow](.github/workflows/check.yml) records the outputs.

A [separate verification guide](VERIFICATION-GUIDE-eunven.md) proves the ratio bound in full, traces the proof of Yi's Theorem 1.4 to published inputs and checks the passage from points to binary data step by step.

Javi Lopez directed this research. OpenAI Codex (GPT-6) contributed extensively to the argument, checking, literature search, code and writing. A separate search using Claude identified Yi's paper as relevant. The article and explanatory text are [CC BY 4.0](LICENSE-DATA). Original code is [MIT](LICENSE).
