# Bilinear-Pencil Open Butterflies and Six-Ray Cubic Rigidity for Eight-Bit APN Permutations

Qian Peng and Peiwei Wu. *Bilinear-Pencil Open Butterflies and Six-Ray Cubic Rigidity for Eight-Bit APN Permutations*. Version 1.0.1, December 2026. [https://doi.org/10.5281/zenodo.24890850](https://doi.org/10.5281/zenodo.24890850).

Qian Peng, corresponding author ([email](mailto:qianpeng@student.unimelb.edu.au), [ORCID](https://orcid.org/0009-0009-2486-2485)), and Peiwei Wu ([ORCID](https://orcid.org/0009-0008-3096-1669)).

[Manuscript (PDF)](manuscript/bilinear-pencil-apn-rigidity.pdf) · [LaTeX source](manuscript/bilinear-pencil-apn-rigidity.tex) · [Release files](https://github.com/zxcipo753/bilinear-pencil-apn-rigidity/releases/tag/v1.0.1)

## Results

For a bilinear-pencil open butterfly with invertible branches, APN forces the diagonal values $B(a,a)$ to span the output space at every half-width. At half-width four the minimum differential uniformity is exactly four. Section 3 gives the pencil, the offset table and a collision attaining the bound.

For cubic permutations in the order-five symmetry class called Class 22, APN forces at least eleven of the seventeen $\mathbb F_{16}$-lines to retain degree three. The six-dropped-line case still has $1{,}112{,}569{,}472$ cubic-top orbits with rank-two $S$ outside the exclusions in the paper.

## Verification sources

The all-width argument is given in Section 2. The directories `round5/` and `round6/` contain the pencil classification, the cubic orbit calculations and their checkers. The [zero-septic representatives](round4/block_orbits.txt), [plane certificates](round4/block_xor_certificates.txt) and [exceptional counts](round4/exception_counts.txt) accompany the eleven-line proof in Section 4. The earlier arithmetic and butterfly modules imported by the later sources are in `round4/` and `round2/butterfly/`. The large generated witness collections for the full plane-identity census are outside this source archive. Section 5 specifies the scope of the recorded kernel and program checks.

## License

The manuscript is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The verification sources are distributed under the [MIT License](LICENSE).
