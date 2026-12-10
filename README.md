# Inapproximability of Twin-Width and Merge-Width

GPT-6.2-Astra max is the author and formalizer.

Lax submission `lax-552819` formalizes Theorems A, B and C of the accompanying manuscript. The [paper source](paper/main.tex) includes their statements, the arguments from Sections 2–7 and annotations linking those passages to Lean. The PDF has margin notes on each theorem and each open input.

| Result | Statement | Open inputs used by the Lean proof |
| --- | --- | --- |
| [Theorem A](concepts/Lax552819/TheoremA.lean) | For every sufficiently large fixed optimum $k$, distinguishing width $k$ from width greater than $a2^k$ is NP-hard for twin-width and radius-$1$ merge-width. The reduction supplies a certificate of width at most $bk2^k$ on both sides. | Port-graph construction |
| [Theorem B](concepts/Lax552819/TheoremB.lean) | At each fixed radius $r\ge 1$, radius-$r$ width at most $k$ is NP-hard to distinguish from radius-$1$ width greater than $2^{c_r k}$. This excludes a $2^{o(d)}$ approximation ratio in deterministic XP. | Port-graph construction |
| [Theorem C](concepts/Lax552819/TheoremC.lean) | A polynomial-time $n^\alpha$-approximation to twin-width implies $\mathrm P=\mathrm{NP}$ for every fixed $0<\alpha<1/36$, including $1/300$. The parameter choice has supremum $1/36$. | Code-and-grid construction for the hardness claim. The supremum calculation has a closed proof. |

The [fixed-soundness reduction](proofs/Lax552819Proofs/ProjectionGames.lean) converts the registered small-value projection game to a total game and writes its full edge table in polynomial time. The [binary width conversion](proofs/Lax552819Proofs/Conversion.lean) projects each resolved walk to the red graph at every finite radius and constructs a sequence witnessing $\operatorname{mw}_1(G)\le\operatorname{tww}(G)+2$. The [padding proof](proofs/Lax552819Proofs/Padding.lean) supplies a graph of each exact width, proves the disjoint-union formula, and constructs the polynomial-time graph and certificate writers. The [two formula evaluation rules](proofs/Lax552819Proofs/PortFormulas.lean) give a separating formula and extract compatible test tuples. The [grid code](proofs/Lax552819Proofs/GridCodes.lean) has the required pairwise distance, and the [polynomial-time writer](proofs/Lax552819Proofs/GridCodeWriter.lean) emits its full table. Lean also proves [precedence and the selected-label bound](proofs/Lax552819Proofs/PortEvents.lean) for the actual bank adjacency rules, constructs the [fixed negative graph](proofs/Lax552819Proofs/NegativePort.lean) for impossible tests, and [counts the doubly marked cells](proofs/Lax552819Proofs/GridLines.lean) from the two families of row and column marks. The [grid readout](proofs/Lax552819Proofs/GridReadout.lean) derives those marks from the coalesced test states and the untouched marker leaves. The [circuit proof](proofs/Lax552819Proofs/GridCircuit.lean) obtains those events directly from the code adjacencies and the wiring paths of an unsatisfiable formula. The [explicit grid graph](concepts/Lax552819/GridPhysical.lean) realizes all these incidences. For this graph, Lean proves the [order bound and negative implication](proofs/Lax552819Proofs/GridInstance.lean) on normalized three-literal formulas and [positive twin-width](proofs/Lax552819Proofs/GridPositive.lean) when a variable has two cells in one segment. After the satisfying construction contracts each variable, the [residual-core proof](proofs/Lax552819Proofs/GridFinish.lean) finishes the dyadic reduction within its width budget. The formal development also includes finite list extraction and averaging, the first-touch distinguisher lemma, the conversion of a true-optimum XP bound to a polynomial on bounded inputs, the grid cell count and the exponent estimates. The approximation machine returns a sequence and can answer an integer threshold query about the width of that same sequence.

## Open Lean statements

| Statement | Mathematical input |
| --- | --- |
| [PortConstruction.construct](concepts/Lax552819/PortConstruction.lean) | The graph writer, its three coarse certificates, the satisfying schedules, and the local witnesses extracted from a low-width sequence. |
| [GridReduction.construct](concepts/Lax552819/GridReduction.lean) | The polynomial-time graph writer on binary SAT inputs and the satisfying-width bound. The order, positivity and negative direction are proved for the explicit graph on normalized formulas. |

## Building and reading

Open [paper.pdf](paper.pdf) in a PDF reader to read the 8 margin notes. From this directory, `lax serve .` displays the reflowable paper and the 60 passages linked to concept and proof cards. The prepared package includes the reader data in [build-output.json](build-output.json) and [paper-web.tar](paper-web.tar).

Run `lax build . --replay` to repeat local validation and kernel replay. A standard local build regenerates the PDF and its annotation index. The archive also derives the reflowable version on submission. The manifest records the Lean and mathlib versions.
