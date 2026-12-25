# Which graphs have uniform last visits

## Original statement

Let $G$ be a finite connected simple undirected graph on $n\ge 2$ vertices. Start a walk at $x$. At each step choose a neighbor of the current vertex uniformly at random. Stop as soon as every vertex has been visited. Write $p^G_{xy}$ for the probability that $y$ is the last vertex visited for the first time, and let $P_G=(p^G_{xy})$.

For every starting vertex $x$, the last new vertex is uniform over the other vertices, so $p^G_{xx}=0$ and $p^G_{xy}=1/(n-1)$ for every $y\ne x$, if and only if $G$ is a cycle $C_n$ or a complete graph $K_n$.

## Source or original work

Ronald L. Graham asked whether other graphs have this uniformity. László Lovász and Peter Winkler established the characterization cited by Philip Weiss. CharlesArnal supplied a Lean argument for the cycle case in the Atlas project.

## Definitions and assumptions

The starting vertex counts as visited at time zero. A cycle has at least three vertices. At order two the complete graph is included.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Can you reconstruct a graph from where its random walks finish?

https://api.stackexchange.com/2.3/revisions/5FC4F529-7221-404D-BFAD-27F3A49971D6?site=mathoverflow&filter=%21X%2Ae7ZtwXGmYxmriqOsSXO

Paper 6b2eab09d1b735231f1fa0b1 / 3 / root

SHA-256: 5b89c7e89a95951464dc5a9530fc3e6837455e1f395625b9273e7e522c4cafa7

Philip Weiss, MathOverflow 519774, first revision, December 17, 2026, paragraphs one through four, uniform matrix on cycles and complete graphs and the converse credited to Lovász and Winkler.

Let $G$ be a finite connected simple graph on $n\ge 2$ vertices.
Define the matrix $P_G=(p_{xy})_{x,y\in V(G)}$, where $p_{xy}$ is the probability that a simple random walk starting at $x$ walks to $y$ last.
The cycle $C_n$ and the complete graph $K_n$ give the same matrix: $p_{xy}=\frac{1}{n-1}$ whenever $x\ne y$ (and 0 otherwise).
An excellent paper of Lovász and Winkler proved that these are the only graphs with this uniform matrix.
