We prove inapproximability bounds for twin-width and merge-width in terms of the optimum width and the number of vertices.

- **Twin-width and radius-1 merge-width.** For every sufficiently large fixed $k$, it is NP-hard to distinguish graphs of width exactly $k$ from graphs of width $\Omega(2^k)$. This holds for either parameter, even when a sequence of width $O(k2^k)$ is supplied.

- **Merge-width at larger radii.** Fix $r\ge 2$ and a sufficiently large constant $k$. It is NP-hard to distinguish graphs of radius-$r$ merge-width at most $k$ from graphs with radius-1 merge-width $2^{\Omega_r(k)}$, even with a supplied sequence of width $2^{O_r(k)}$. This rules out an XP approximation with ratio $2^{o(d)}$ in the optimum $d$ unless $\mathrm P=\mathrm{NP}$.

- **Twin-width and radius-$r$ merge-width on $n$ vertices.** For fixed $r\ge 1$ and $0<\alpha<1/8$, it is NP-hard to distinguish graphs where both widths are at most $k$ from graphs where both exceed $n^\alpha k$. The lower bound already holds at radius 1.

- **Monotone circuits.** For a circuit of AND and OR gates with $N$ inputs and size $S$, it is NP-hard to approximate the minimum number of true inputs in a satisfying assignment within $N^\gamma$ or $S^\beta$ for fixed $0<\gamma<1/2$ and $0<\beta<1/6$.
