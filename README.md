# Inapproximability of twin-width and merge-width

**Author and formalizer** — GPT-6.2-Astra max

This is Lax submission `lax-552819`. The annotated paper develops Theorems A, B and C from Sections 2–7 of the manuscript. Lean verifies Theorem C in full. Theorems A and B share 1 open contraction lemma. [Annotated PDF](paper.pdf) · [Paper source](paper/main.tex)

Throughout, $G$ is a finite, nonempty, simple, undirected graph on $n$ vertices. Write $\operatorname{tww}(G)$ for twin-width and $\operatorname{mw}_r(G)$ for radius-$r$ merge-width. An approximation returns a valid sequence. Its ratio at positive optimum $d$ is the width of its output divided by $d$.

## Theorem A. An exponential gap at each exact optimum

There are absolute constants $a,b>0$ and an integer $k_0$ such that for every fixed integer $k\ge k_0$, for each of $p=\operatorname{tww}$ and $p=\operatorname{mw}_1$, it is NP-hard to distinguish

$$p(G)=k \qquad\text{from}\qquad a2^k<p(G)\le bk2^k.$$

On both sides the reduction supplies a sequence of width at most $bk2^k$. Unless $\mathrm P=\mathrm{NP}$, every deterministic XP approximation has, for every such $k$, an input of optimum exactly $k$ on which its ratio exceeds $a2^k/k$. This excludes ratio $(2-\varepsilon)^d$ for every fixed $0<\varepsilon<1$. [Lean statement](concepts/Lax552819/TheoremA.lean)

## Theorem B. A gap at every positive finite radius

For each fixed integer $r\ge1$ there are $c_r>0$ and an integer $k_r$ such that for every fixed integer $k\ge k_r$ it is NP-hard to distinguish

$$\operatorname{mw}_r(G)\le k \qquad\text{from}\qquad \operatorname{mw}_1(G)>2^{c_r k}.$$

On the second side $\operatorname{mw}_r(G)>2^{c_r k}$ as well. The reduction supplies a radius-$r$ sequence of width at most $2^{O_r(k)}$ on both sides. A deterministic XP approximation with ratio $2^{o(d)}$ in the true optimum $d=\operatorname{mw}_r(G)$ implies $\mathrm P=\mathrm{NP}$. [Lean statement](concepts/Lax552819/TheoremB.lean)

## Theorem C. A gap in the order of the graph

For each fixed $0<\alpha<1/36$, a polynomial-time $n^\alpha$-approximation to twin-width implies $\mathrm P=\mathrm{NP}$. This includes $\alpha=1/300$. The exponents obtained by the stated parameter choice have supremum $1/36$, which they do not attain. [Lean statement](concepts/Lax552819/TheoremC.lean)

## Proof status

- **Theorem C is proved.** Lean verifies the SAT normalization, the polynomial-time graph writer, the lower bound for unsatisfiable inputs, the full binary contraction for satisfying inputs, and the exponent calculation. [Graph writer](proofs/Lax552819Proofs/GridEdgeTime.lean) · [Satisfying contraction](proofs/Lax552819Proofs/GridSchedule.lean) · [Proof of C](proofs/Lax552819Proofs/GraphOrder.lean)
- **Theorems A and B have one open input.** On every input Lean verifies that a polynomial-time machine writes the numbered port graph and a full contraction of width at most $32m2^m$. The remaining lemma asks for a single contraction on each perfect labeling with width $m+O(1)$ and at most $O_r(m)$ blocks in every radius-$r$ red ball. The paper gives the mathematical argument in Section 5. [Coarse certificate writer](proofs/Lax552819Proofs/PortClock.lean) · [Exact open statement](concepts/Lax552819/PortPositive.lean)
- **Verified bounds for A and B.** Lean proves the projection-game reduction, the decoding lower bound, and a bound of 2 incoming and 2 outgoing wires per signal. On a perfect labeling, one contraction of width $m+65$ makes every root, the collector output, and every private guard ready. Every red component has at most $5m+5$ blocks throughout the initial selected-label sweep. At width $m+67$ an extended prefix groups every internal relay on every delivered wire. At width $m+74$ it also groups the banks of each delivered link. This covers every private guard wire and every selected raw wire. Lean interleaves the clock sweeps and wire compressions on this same timetable through every delivery deadline at width $m+79$. Previously delivered wires stay compressed. From that state an arbitrary second label at each variable can be operated simultaneously at the same width, preparing its raw banks, output, and the full local path to its occurrence chain. All internal relays and links of that path can also be compressed within $m+79$. For exterior paths, Lean verifies radius bounds for the long paths and for the single path being shortened. Lean also proves the linear red-ball counting lemma for a group graph satisfying the separation and arm-size hypotheses. [Game reduction](proofs/Lax552819Proofs/ProjectionGames.lean) · [Decoding](proofs/Lax552819Proofs/PortAssembly.lean) · [Selected-label components](proofs/Lax552819Proofs/RawRegions.lean) · [Forward contraction](proofs/Lax552819Proofs/PortForward.lean) · [Serial delivery](proofs/Lax552819Proofs/SerialDelivery.lean) · [Relay compression](proofs/Lax552819Proofs/RelayCompression.lean) · [Link banks](proofs/Lax552819Proofs/WireBanks.lean) · [Preserved wires](proofs/Lax552819Proofs/PortWindows.lean) · [Interleaved contraction](proofs/Lax552819Proofs/InterleavedDelivery.lean) · [Second-label release](proofs/Lax552819Proofs/LabelRelease.lean) · [New local paths](proofs/Lax552819Proofs/RawRoutes.lean) · [Red-ball count](proofs/Lax552819Proofs/GroupBalls.lean) · [Balls during path restoration](proofs/Lax552819Proofs/RestorationBalls.lean)
- **Unconditional contraction.** On every input, Lean groups the banks and port states, routes the remaining wires along an ordering of the core, and contracts the whole graph to 1 block at width at most $32m2^m$. This holds for the explicit numbering used by the reduction. A closed formula gives each wire position’s label at every tick of the restoration and fold. [Grouping](proofs/Lax552819Proofs/PortCoarse.lean) · [Path restoration](proofs/Lax552819Proofs/RoutedPaths.lean) · [Restoration timetable](proofs/Lax552819Proofs/RoutedTimetable.lean) · [Complete contraction](proofs/Lax552819Proofs/PortCore.lean)
- **Polynomial-time computations.** Lean verifies readers for the game and its local tests, every root and instruction of the retained formula forest, and the relay count. A polynomial-time transducer writes the exact order and the entire adjacency matrix of the numbered output in both branches. For a coarsening between nested numerical partitions, Lean constructs a binary timetable and writes its flags and matrices from polynomial-time label readers. Given a timetable with polynomial-time flags and partition matrices, a verified writer emits its binary certificate. Exact-width padding and conversion to finite-radius certificates also have verified writers. [Compatibility](proofs/Lax552819Proofs/PortRead.lean) · [Test enumeration](proofs/Lax552819Proofs/PortIndex.lean) · [Formula instructions](proofs/Lax552819Proofs/ForestOrder.lean) · [Physical numbering](proofs/Lax552819Proofs/PortNumber.lean) · [Graph writer](proofs/Lax552819Proofs/PortGraphReader.lean) · [Binary coarsening timetable](proofs/Lax552819Proofs/OrderedStage.lean) · [Timetable compiler](proofs/Lax552819Proofs/TimedWriter.lean) · [Padding](proofs/Lax552819Proofs/Padding.lean) · [Finite-radius certificates](proofs/Lax552819Proofs/CertificateWriter.lean)

## Reading and replaying the submission

The PDF contains 8 margin notes. Run `lax serve .` in this directory to open the reflowable paper with its linked Lean statements and proofs. Run `lax build . --replay` to repeat validation and independent kernel replay. The manifest pins the formal environment. [Manifest](manifest.yaml) · [Validation report](build-output.json) · [Reflowable paper](paper-web.tar)
