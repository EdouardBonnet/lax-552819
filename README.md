# Inapproximability of Twin-Width and Merge-Width

Lax submission `lax-552819` formalizes Theorems A, B and C of the accompanying manuscript. The [paper source](paper/main.tex) includes their statements, the arguments from Sections 2–7 and annotations linking those passages to Lean. The PDF has margin notes on each theorem and each open input.

| Result | Statement | Open inputs used by the Lean proof |
| --- | --- | --- |
| [Theorem A](concepts/Lax552819/TheoremA.lean) | For every sufficiently large fixed optimum $k$, distinguishing width $k$ from width greater than $a2^k$ is NP-hard for twin-width and radius-$1$ merge-width. The reduction supplies a certificate of width at most $bk2^k$ on both sides. | Fixed-soundness projection games, port-graph construction, width conversion and exact-width padding |
| [Theorem B](concepts/Lax552819/TheoremB.lean) | At each fixed radius $r\ge 1$, radius-$r$ width at most $k$ is NP-hard to distinguish from radius-$1$ width greater than $2^{c_r k}$. This excludes a $2^{o(d)}$ approximation ratio in deterministic XP. | Fixed-soundness projection games and port-graph construction |
| [Theorem C](concepts/Lax552819/TheoremC.lean) | A polynomial-time $n^\alpha$-approximation to twin-width implies $\mathrm P=\mathrm{NP}$ for every fixed $0<\alpha<1/36$, including $1/300$. The parameter choice has supremum $1/36$. | Code-and-grid construction for the hardness claim. The supremum calculation has a closed proof. |

The formal development includes finite list extraction and averaging, the first-touch distinguisher lemma, the conversion of a true-optimum XP bound to a polynomial on bounded inputs, the grid cell count and the exponent estimates. The approximation machine returns a sequence and can answer an integer threshold query about the width of that same sequence.

## Open Lean statements

| Statement | Mathematical input |
| --- | --- |
| [ProjectionGames.fixed_soundness](concepts/Lax552819/ProjectionGames.lean) | A polynomial-time SAT reduction with perfect completeness, bounded alphabets and arbitrarily small fixed soundness. The paper cites Dinur and Steurer, Theorem 6.2. |
| [PortConstruction.construct](concepts/Lax552819/PortConstruction.lean) | The graph writer, its three coarse certificates, the satisfying schedules, and the local witnesses extracted from a low-width sequence. |
| [Widths.conversion](concepts/Lax552819/Widths.lean) | The inequality $\operatorname{mw}_1(G)\le\operatorname{tww}(G)+2$ for binary construction sequences. The paper cites Dreier and Toruńczyk, Lemma 7.2. |
| [Padding.pad](concepts/Lax552819/Padding.lean) | Exact-width padding by disjoint union, including the polynomial-time certificate writer. |
| [GridReduction.construct](concepts/Lax552819/GridReduction.lean) | The code-and-grid graph writer, its size and satisfying-width bounds, and the marked cells extracted on an unsatisfiable input. |

## Building and reading

Open [paper.pdf](paper.pdf) in a PDF reader to read the 8 margin notes. From this directory, `lax serve .` displays the reflowable paper and the 32 passages linked to concept and proof cards. The prepared package includes the reader data in [build-output.json](build-output.json) and [paper-web.tar](paper-web.tar).

Run `lax build . --replay` to repeat local validation and kernel replay. A standard local build regenerates the PDF and its annotation index. The archive also derives the reflowable version on submission. The manifest records the Lean and mathlib versions. It leaves authorship blank because the source manuscript supplies no byline.
