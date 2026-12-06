# Bilinear-Pencil Open Butterflies and Six-Ray Cubic Rigidity for Eight-Bit APN Permutations

**Authors:** Qian Peng (corresponding author, `qianpeng@student.unimelb.edu.au`, ORCID: [0009-0009-2486-2485](https://orcid.org/0009-0009-2486-2485)), Peiwei Wu (ORCID: [0009-0008-3096-1669](https://orcid.org/0009-0008-3096-1669))

## Overview

This repository accompanies the preprint *Bilinear-Pencil Open Butterflies and Six-Ray Cubic Rigidity for Eight-Bit APN Permutations* (`manuscript/bilinear-pencil-apn-rigidity.pdf`).

1. **All-Width Diagonal Span Obstruction (Theorem 1.1):** For every half-width $m \ge 1$, any APN bilinear-pencil open butterfly $R_x(y) = Ay + B(x,y) + Q(x)$ on $\mathbb{F}_2^m \times \mathbb{F}_2^m$ with invertible rows (possibly nonsymmetric bilinear $B$ and arbitrary-degree $Q$) must satisfy $\langle B(a,a) : a \in V \rangle = V$ (even width via a three-cycle parity obstruction on alternating forms with one-dimensional radical; odd width via $W^2 = 2^m$ Walsh contradiction).
2. **Complete Sharp Eight-Bit ($m = 4$) Exclusion (Theorem 1.2):** Classifying all admissible four-bit row spaces into $14$ three-dimensional and $62$ four-dimensional conjugacy classes (separated by the rank histogram of $XY + X^2 + Y^2 + XYX$) and exhausting all $212{,}400$ surviving representatives and all arbitrary-degree offsets shows every eight-bit bilinear-pencil open butterfly satisfies $\delta(H_R) \ge 4$. The bound is sharp ($224$ terminal permutations at $\delta = 4$, $240$ at $\delta = 8$).
3. **Eleven-Line Rigidity and Six-Ray Cubic Exclusions in Class 22 (Theorem 1.3):** Every degree-three Class 22 APN permutation on $\mathbb{F}_{256}$ retains cubic degree on at least $11$ of the $17$ one-dimensional $\mathbb{F}_{16}$-subspaces ($4{,}959{,}241 \cdot 2^{88}$ functions excluded). At $z = 6$, every cubic top with $\operatorname{rank}_{\mathbb{F}_{16}} S \le 1$ is excluded ($864{,}924{,}507{,}982{,}080 \cdot 2^{56}$ functions), together with all $477{,}438$ complementary rank-one orbits at $z \in \{4, 5\}$. We record the exact boundary to Twelve-Line Rigidity ($1{,}112{,}569{,}472$ rank-two $S$ orbits) and the complete rank-one $J$ census ($105{,}041{,}198{,}014$ orbits).

## Repository Layout

- `manuscript/bilinear-pencil-apn-rigidity.tex` and `.pdf` -- Preprint source and compiled PDF (zero Tectonic warnings).
- `round5/` -- Lean 4 modules and C++20/Python generators and verifiers for Eleven-Line Rigidity, six-ray $S=0$/rank-one $J$ exclusions, and permutation-moment sieves.
- `round6/` -- Lean 4 modules (all-width diagonal span, three-cycle parity, sharpness $\delta=4$ witness `SharpFour.lean`, coordinate transport, and binding certificates), C++20/Python dual enumerators/solvers, `RESULTS.json`, and summary TSV tables (`results/`).

## Author Contributions and Use of AI

Qian Peng and Peiwei Wu conceived the research program, posed the bilinear-pencil open butterfly and Class 22 cubic rigidity problems, directed the proof strategy, and take full responsibility for the mathematical content of the paper. AI assistants (Codex and Antigravity) contributed substantially to proof exploration, verification scripting, Lean 4 formalization, and manuscript drafting.

## License

- Manuscript (`manuscript/`): CC BY 4.0.
- Lean 4 proofs and verification code (`round5/`, `round6/`): MIT License.
