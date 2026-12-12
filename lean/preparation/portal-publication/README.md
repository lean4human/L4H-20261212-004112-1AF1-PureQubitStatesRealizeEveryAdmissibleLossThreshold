# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Do pure qubit states realize every admissible particle loss threshold?

## Original statement

    For every integer $N\ge 2$ and every integer $m$ with $0\le m\le N-2$, does there exist a unit vector $\psi\in(\mathbb C^2)^{\otimes N}$ with the following properties?
    
    1. The pure-state density matrix $\rho=|\psi\rangle\langle\psi|$ is entangled.
    2. For every set $J$ of exactly $m$ qubits, the reduced state $\operatorname{Tr}_J(\rho)$ is entangled.
    3. For every set $J$ of exactly $m+1$ qubits, the reduced state $\operatorname{Tr}_J(\rho)$ is fully separable.

## Source or original work

    Quinta, André, Burchardt and Życzkowski, Cut-resistant links and multipartite entanglement resistant to particle loss. Preprint version one, Section Six, page ten, right column, open problem a.

## Definitions and assumptions

    Each party is a qubit with local Hilbert space $\mathbb C^2$. The partial trace $\operatorname{Tr}_J$ removes the parties in $J$. A state on a set of parties is fully separable if it is a finite convex combination of tensor products of local density matrices, each positive semidefinite with trace one. A state is entangled if it fails full separability. The same $\psi$ must satisfy all the loss conditions for a given pair $(N,m)$.
