# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Which graphs have uniform last visits

## Original statement

    Let $G$ be a finite connected simple undirected graph on $n\ge 2$ vertices. Start a walk at $x$. At each step choose a neighbor of the current vertex uniformly at random. Stop as soon as every vertex has been visited. Write $p^G_{xy}$ for the probability that $y$ is the last vertex visited for the first time, and let $P_G=(p^G_{xy})$.
    
    For every starting vertex $x$, the last new vertex is uniform over the other vertices, so $p^G_{xx}=0$ and $p^G_{xy}=1/(n-1)$ for every $y\ne x$, if and only if $G$ is a cycle $C_n$ or a complete graph $K_n$.

## Source or original work

    Ronald L. Graham asked whether other graphs have this uniformity. László Lovász and Peter Winkler established the characterization cited by Philip Weiss. CharlesArnal supplied a Lean argument for the cycle case in the Atlas project.

## Definitions and assumptions

    The starting vertex counts as visited at time zero. A cycle has at least three vertices. At order two the complete graph is included.
